import Obligations.InterestForUse
import Obligations.Consistency

namespace Obligations.Audit.UseInterestConsistency
open InterestForUse Consistency PaymentAllocation DesignatedPayment PaymentComponents
open CurrencyClause (Rounding)

structure History (s : Sales K P I) where
  opening : Account s
  regime : Regime
  calendar : Nat → Day
  capitalization : Capitalization
  rounding : Rounding
  paid : Nat

variable {K P I : Type} {s : Sales K P I}

/-- Увеличение требования по процентам отдельно от проводки по договору. -/
def accrued (h : History s) (day : Nat) : Except Issue Nat := do
  let a := h.opening
  if day < a.throughDay then throw .periodReversed
  if day = a.throughDay || h.regime.benchmark.isNone then return 0
  let base ← h.capitalization.base (a.accounts.debt a.side)
  let sum ← accrueDays a.throughDay day (fun i => interestOnDay base h.regime (h.calendar i))
  let .ok due := sum.quote .one h.rounding | throw .roundingNeeded
  return due

def addInterest (d : Debt) (amount : Nat) : Debt :=
  { d with useInterest := d.useInterest + amount }

def close (h : History s) (day : Nat) :=
  h.opening.closePeriod day h.regime h.calendar h.capitalization h.rounding

theorem closing (h : History s) (day : Nat) :
    (close h day).map (fun a =>
      (a.side,a.throughDay,a.accounts.debt a.side,a.accounts.debt (other a.side),
       (a.accounts.charges a.side).priority)) =
    (accrued h day).map (fun amount =>
      let a := h.opening
      (a.side,day,addInterest (a.accounts.debt a.side) amount,a.accounts.debt (other a.side),
       (a.accounts.charges a.side).priority)) := by
  obtain ⟨⟨side,accounts,start⟩,regime,calendar,cap,rounding,paid⟩ := h
  by_cases reversed : day < start
  · simp [close,accrued,Account.closePeriod,reversed,Except.map]; rfl
  by_cases same : day = start
  · subst day
    cases side <;> simp [close,accrued,Account.closePeriod,Accounts.debt,other,
      addInterest,Except.map,bind,Except.bind,pure,Except.pure]
  by_cases inactive : regime.benchmark.isNone = true
  · cases side <;> simp [close,accrued,Account.closePeriod,reversed,same,inactive,
      Accounts.debt,other,addInterest,Except.map,bind,Except.bind,pure,Except.pure]
  cases base : cap.base (accounts.debt side) with
  | error err => simp [close,accrued,Account.closePeriod,reversed,same,inactive,base,
      bind,Except.bind,Except.map,pure,Except.pure]
  | ok n =>
    cases total : accrueDays start day (fun i => interestOnDay n regime (calendar i)) with
    | error err => simp [close,accrued,Account.closePeriod,reversed,same,inactive,base,total,
        bind,Except.bind,Except.map,pure,Except.pure]
    | ok value =>
      cases quoted : value.quote .one rounding <;> cases side <;>
        simp [close,accrued,Account.closePeriod,reversed,same,inactive,base,total,quoted,
          bind,Except.bind,Except.map,pure,Except.pure,addInterest,Accounts.debt,
          Accounts.charges,other] at *


variable [DecidableEq K]

structure Balances where
  original : Debt
  remaining : Debt
  otherDebt : Debt
  excess : Nat

def calculated (h : History s) (day : Nat) : Except Issue Balances :=
  (accrued h day).map fun amount =>
    let a := h.opening
    let debt := addInterest (a.accounts.debt a.side) amount
    let result := debt.settle h.paid (a.accounts.charges a.side).priority
    ⟨debt,result.remaining,a.accounts.debt (other a.side),result.unapplied⟩

inductive Finding where
  | issue (err : Issue)
  | before (debt : Debt)
  | after (debt otherDebt : Debt) (excess : Nat)

def period : Model (History s) Unit Unit Unit Finding (Except Issue Balances) where
  admissible a := a.knownThrough.before a.cut = false
  possible a out := out = calculated a.history a.cut.day ∧
    ∀ b, out = .ok b → b.remaining.total + a.history.paid = b.original.total + b.excess
  derives a _ _ f := match f with
    | .issue err => close a.history a.cut.day = .error err
    | .before debt => ∃ c, close a.history a.cut.day = .ok c ∧ c.accounts.debt c.side = debt
    | .after d e n => ∃ c r, close a.history a.cut.day = .ok c ∧ c.pay a.history.paid = .ok r ∧
        r.1.accounts.debt c.side = d ∧ r.1.accounts.debt (other c.side) = e ∧ r.2 = n
  satisfies out _ f := match out,f with
    | .error e,.issue err => e = err
    | .ok b,.before d => b.original = d
    | .ok b,.after d e n => b.remaining = d ∧ b.otherDebt = e ∧ b.excess = n
    | _,_ => False
  gap _ _ := False

theorem period_realizable : JointlyRealizable (period (s := s)) := by
  intro a _
  let h := a.history
  let day := a.cut.day
  refine ⟨calculated h day, ⟨rfl,?_⟩,?_⟩
  · intro b eq
    cases due : accrued h day <;> simp [calculated,due,Except.map] at eq
    subst b
    exact settlementConserves _ _ _
  · intro _ _ f proof
    have hc := closing h day
    cases outcome : close h day with
    | error err =>
      cases due : accrued h day <;> simp [outcome,due,Except.map] at hc
      cases f with
      | issue e => change close h day = _ at proof; simp_all [period,calculated,Except.map]
      | before _ => obtain ⟨c,found,_⟩ := proof; rw [outcome] at found; contradiction
      | after _ _ _ => obtain ⟨c,_,found,_⟩ := proof; rw [outcome] at found; contradiction
    | ok c =>
      cases due : accrued h day <;> simp [outcome,due,Except.map] at hc
      obtain ⟨side,_,original,otherDebt,priority⟩ := hc
      cases f with
      | issue e => change close h day = _ at proof; rw [outcome] at proof; contradiction
      | before d =>
        obtain ⟨cc,found,hd⟩ := proof
        rw [outcome] at found
        cases found
        simpa [period,calculated,due,Except.map] using original.symm.trans hd
      | after d e n =>
        obtain ⟨cc,r,found,posted,hd,he,hn⟩ := proof
        rw [outcome] at found
        cases found
        have idKnown : s.lookup (s.contract c.side).id = some c.side := by
          cases c.side
          · exact (lookupContractIds s).1
          · exact (lookupContractIds s).2
        have result := designatedResult c.accounts _ c.throughDay h.paid c.side idKnown
        cases entry : c.accounts.payById (s.contract c.side).id c.throughDay h.paid <;>
          simp [Account.pay,entry,bind,Except.bind,pure,Except.pure] at posted
        subst r
        simp [entry,Except.map,original,priority] at result
        simp_all [period,calculated,Except.map,h,day]

/-- После успешного закрытия периода назначенный платёж действительно
порождает проводку по тому же договору. -/
theorem payment_exists (c : Account s) (paid : Nat) : ∃ r, c.pay paid = .ok r := by
  have identified : s.lookup (s.contract c.side).id = some c.side := by
    cases c.side
    · exact (lookupContractIds s).1
    · exact (lookupContractIds s).2
  have posted := designatedResult c.accounts _ c.throughDay paid c.side identified
  cases hr : c.accounts.payById (s.contract c.side).id c.throughDay paid with
  | error err => simp [hr,Except.map] at posted
  | ok r => exact ⟨({c with accounts := r.after},r.unapplied),by simp [Account.pay,hr,bind,Except.bind,pure,Except.pure]⟩

theorem period_compatible : Compatible (period (s := s)) :=
  joint_implies_compatible _ period_realizable

end Obligations.Audit.UseInterestConsistency
