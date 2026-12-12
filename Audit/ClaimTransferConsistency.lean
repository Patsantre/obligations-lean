import Obligations.ClaimTransferPayment
import Audit.JointComposition

namespace Obligations.Audit.ClaimTransferConsistency
open ClaimTransfer Consistency
open Surety (Moment)

structure History (K P I : Type) where
  claim : Claim K P I
  deal : K
  buyer : P
  effective : Moment
  amount : Nat
  payments : List (Bool × Nat)

private def file (h : History K P I) : File K P I :=
  {claim := h.claim,opening := h.effective,completeThrough := h.effective,opensBeforeEntries := true
   proposal := {id := h.deal,move := ⟨h.claim.id,h.claim.debtor,h.claim.creditor,h.buyer,h.effective⟩,
                route := .agreement true true}
   scope := {principal := .amount h.amount}}

private def acquired (h : History K P I) : Nat :=
  if h.claim.character = .ordinary then min h.amount h.claim.quantity else 0

private def ready (h : History K P I) : Prop :=
  h.claim.monetary = true ∧ h.buyer ≠ h.claim.creditor ∧ h.buyer ≠ h.claim.debtor ∧
  h.claim.creditor ≠ h.claim.debtor ∧ 0 < h.claim.quantity ∧ 0 < h.amount

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

/-- Семантика двух счетов. При личном праве весь остаток остаётся
за первоначальным кредитором, обозначенным полем holder. -/
theorem move_result (h : History K P I) (valid : ready h) :
    ∃ a, (file h).atTime h.effective = .ok a ∧
      (if h.claim.character = .ordinary then
        a.holder = h.buyer ∧ a.holderBalance = acquired h ∧ a.retained = h.claim.quantity - acquired h
       else a.holder = h.claim.creditor ∧ a.holderBalance = h.claim.quantity ∧ a.retained = 0) ∧
      a.discharged = 0 ∧ a.otherUnapplied = 0 := by
  obtain ⟨money,buyer,debtor,_,pos,assigned⟩ := valid
  have before : h.effective.before h.effective = false := by simp [Surety.Moment.before]
  have positive : 0 < min h.amount h.claim.quantity := by omega
  have diff := Ne.symm buyer
  cases character : h.claim.character <;>
    simp [file,File.atTime,File.includesMove,File.paymentRows,rowsThrough,Account.opening,
      File.move,Proposal.atTime,Scope.divide,Portion.resolve,Division.forDestination,Account.afterAcquisition,
      Route.established,Finding.passes,Finding.protectsAssignorNotice,Account.holderBalance,acquired,
      character,before,diff,debtor,Nat.ne_of_gt pos,Nat.ne_of_gt positive,money,
      pure,Except.pure,bind,Except.bind] <;> try omega

def credited (a : Account K P n) (xs : List (Bool × Nat)) :=
  xs.foldl (fun s row => s.credit row.2 row.1) a

def sumFor (side : Bool) (xs : List (Bool × Nat)) : Nat :=
  match xs with
  | [] => 0
  | (tag,cash) :: rest => (if tag = side then cash else 0) + sumFor side rest

theorem credit_history (a : Account K P n) (xs : List (Bool × Nat)) :
    let b := credited a xs
    b.holderBalance = a.holderBalance - sumFor false xs ∧ b.retained = a.retained - sumFor true xs ∧
    b.otherUnapplied = a.otherUnapplied + (sumFor false xs - a.holderBalance) + (sumFor true xs - a.retained) ∧
    b.holder = a.holder := by
  induction xs generalizing a with
  | nil => simp [credited,sumFor]
  | cons row rest ih =>
    obtain ⟨side,cash⟩ := row
    change (credited (a.credit cash side) rest).holderBalance = _ ∧
      (credited (a.credit cash side) rest).retained = _ ∧
      (credited (a.credit cash side) rest).otherUnapplied = _ ∧ (credited (a.credit cash side) rest).holder = _
    obtain ⟨hb,rb,extra,holder⟩ := ih (a.credit cash side)
    rw [hb,rb,extra,holder]
    have bound := a.withinRemaining
    cases side <;> simp [sumFor,Account.credit,Account.holderBalance] <;> omega

structure Result (P : Type) where
  holder : P
  holderLeft : Nat
  retainedLeft : Nat
  excess : Nat
  discharged : Nat

private def result (a : Account K P n) : Result P :=
  ⟨a.holder,a.holderBalance,a.retained,a.otherUnapplied,a.discharged⟩

private def expected (h : History K P I) : Result P :=
  let passes := h.claim.character == .ordinary
  let holder := if passes then h.buyer else h.claim.creditor
  let main := if passes then acquired h else h.claim.quantity
  let rest := h.claim.quantity - main
  let x := sumFor false h.payments
  let y := sumFor true h.payments
  ⟨holder,main-x,rest-y,(x-main)+(y-rest),min x main + min y rest⟩

theorem settlement (h : History K P I) (valid : ready h) :
    ∃ a, (file h).atTime h.effective = .ok a ∧ result (credited a h.payments) = expected h := by
  obtain ⟨a,ok,parts,_,unused⟩ := move_result h valid
  refine ⟨a,ok,?_⟩
  let b := credited a h.payments
  obtain ⟨left,right,over,holder⟩ := credit_history a h.payments
  have bal : b.holderBalance + b.retained + b.discharged = h.claim.quantity := by
    have le := b.withinRemaining
    have eq := b.balanced
    change b.remaining-b.retained+b.retained+b.discharged = h.claim.quantity
    change b.remaining+b.discharged = h.claim.quantity at eq
    omega
  change b.holderBalance = _ at left
  change b.retained = _ at right
  change b.otherUnapplied = _ at over
  change b.holder = _ at holder
  have cap : acquired h ≤ h.claim.quantity := by unfold acquired; split <;> omega
  change result b = expected h
  by_cases ordinary : h.claim.character = .ordinary <;> simp [ordinary] at parts <;>
    obtain ⟨who,l,r⟩ := parts <;>
    simp [result,expected,ordinary,holder,who,left,right,over,l,r,unused] <;> omega

inductive Finding (P : Type) where
  | recorded (v : Result P)
  | creditor (who : P)
  | balances (holder retained : Nat)
  | paidAndExcess (paid excess : Nat)

def model : Model (History K P I) Unit Unit Unit (Finding P) (Result P) where
  admissible a := ready a.history ∧ a.cut.before a.history.effective = false
  possible a o := o = expected a.history
  derives a _ _ f := let h := a.history
    match f with
    | .recorded v => ∃ s, (file h).atTime h.effective = .ok s ∧ v = result (credited s h.payments)
    | .creditor who => who = (expected h).holder
    | .balances x y => x = (expected h).holderLeft ∧ y = (expected h).retainedLeft
    | .paidAndExcess x y => x = (expected h).discharged ∧ y = (expected h).excess
  satisfies o _ f := match f with
    | .recorded v => v = o
    | .creditor who => who = o.holder
    | .balances x y => x = o.holderLeft ∧ y = o.retainedLeft
    | .paidAndExcess x y => x = o.discharged ∧ y = o.excess
  gap _ _ := False

theorem transfer_realizable : JointlyRealizable (model (K := K) (P := P) (I := I)) := by
  intro a ⟨valid,_⟩
  refine ⟨expected a.history,rfl,?_⟩
  intro _ _ f rule
  cases f with
  | recorded v =>
    obtain ⟨s,ok,eq⟩ := settlement _ valid
    obtain ⟨other,run,rfl⟩ := rule
    cases Except.ok.inj (ok.symm.trans run)
    exact eq
  | creditor _ | balances _ _ | paidAndExcess _ _ => exact rule

/-- The state immediately after the attempted transfer, before any later
payments, including when a personal right stays with its original holder. -/
theorem opening_witness (a : Assessment (History K P I) Unit) (valid : model.admissible a)
    (opening : a.history.payments = []) (o : Result P) :
    Composition.Witness model a o ↔ o =
      (if a.history.claim.character = .ordinary then
        ⟨a.history.buyer,min a.history.amount a.history.claim.quantity,
          a.history.claim.quantity - min a.history.amount a.history.claim.quantity,0,0⟩
       else ⟨a.history.claim.creditor,a.history.claim.quantity,0,0,0⟩) := by
  obtain ⟨ref,w⟩ := transfer_realizable a valid
  have eq : expected a.history =
      (if a.history.claim.character = .ordinary then
        ⟨a.history.buyer,min a.history.amount a.history.claim.quantity,
          a.history.claim.quantity - min a.history.amount a.history.claim.quantity,0,0⟩
       else ⟨a.history.claim.creditor,a.history.claim.quantity,0,0,0⟩) := by
    by_cases ordinary : a.history.claim.character = .ordinary <;>
      simp [expected,acquired,opening,sumFor,ordinary]
  exact ⟨fun h => h.1.trans eq, fun h => (h.trans (w.1.trans eq).symm) ▸ w⟩

/-- Любая выписка с той же сделкой, условиями и объёмом передаёт
начальный счёт по тем же правилам независимо от списка уведомлений. -/
theorem move_witness (a : Assessment (History K P I) Unit) (valid : model.admissible a)
    (opening : a.history.payments = []) (f : File K P I) (claim : f.claim = a.history.claim)
    (proposal : f.proposal = (file a.history).proposal) (terms : f.terms = {})
    (scope : f.scope = {principal := .amount a.history.amount})
    (s : Account K P f.claim.quantity) (run : f.move (Account.opening f.claim) = .ok s) :
    Composition.Witness model a (result s) := by
  obtain ⟨ref,ok,eq⟩ := settlement a.history valid.1
  have move : (file a.history).move (Account.opening a.history.claim) = .ok ref := by
    have same : a.history.effective.before a.history.effective = false := by simp [Surety.Moment.before]
    simp [File.atTime,File.includesMove,File.paymentRows,file,same,rowsThrough,
      Account.opening,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    · cases ok
      assumption
  have out := congrArg (Except.map result) run
  have original := congrArg (Except.map result) move
  cases f
  simp only [file] at claim proposal terms scope
  subst_vars
  obtain ⟨w,hw⟩ := transfer_realizable a valid
  have sameResult : result s = expected a.history := by
    rw [opening] at eq
    change result ref = expected a.history at eq
    apply Eq.trans _ eq
    exact Except.ok.inj (out.symm.trans original)
  exact (sameResult.trans hw.1.symm) ▸ hw

theorem transfer_compatible : Compatible (model (K := K) (P := P) (I := I)) :=
  joint_implies_compatible _ transfer_realizable

end Obligations.Audit.ClaimTransferConsistency
