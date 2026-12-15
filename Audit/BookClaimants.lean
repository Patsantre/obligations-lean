import Audit.BookLodging
namespace Obligations.Audit.BookLodging
open Deposit Consistency Composition SolidaryCreditors
open Surety (Moment)
variable {P : Type} [DecidableEq P] {l : BookDeposit.Ledger P} {o : BookDeposit.Totals}
variable {n m : Nat} {x : BookCoDebtors.Extension l o n} {v : Venue}

/-- Отдельная реконструкция состава кредиторов после платежа содолжника.
Для второй стороны рассматривается только позиция покупателя. -/
structure Pool (x : BookCoDebtors.Extension l o n) (m : Nat) where
  solid : x.grounds.regime = .solidary
  unpaid : 0 < BookCoDebtors.remaining x
  parties : PluralObligation.Parties P m
  buyer : parties.opposite = l.buyer
  seller : Fin m
  same : parties.member seller = l.seller
  deferred : Fin m → Nat
  notices : List (Demand m)
  target : Fin m
  actual : P
  authority : ProperRecipient.Authority
  amount : Nat
  positive : 0 < amount
  within : amount ≤ BookCoDebtors.remaining x

variable (p : Pool x m)

def terms : Terms m := ⟨l.cut.day,p.deferred⟩
def claimants := direction (terms p) p.notices l.cut.day
def direct : Assessment (SolidaryCreditorConsistency.History P m (BookCoDebtors.remaining x)) Unit :=
  let now := BookCoDebtors.atStep l 3
  ⟨⟨p.parties,.start _,terms p,p.notices,p.target,p.actual,p.authority,p.amount⟩,now,now,()⟩

def answer := (checkRecipient p.parties (claimants p) p.target p.actual p.authority).map
    (fun _ => BookCoDebtors.remaining x - p.amount)

def directLaw :=
  Witness SolidaryCreditorConsistency.model (direct p) ⟨claimants p,answer p⟩ ∧
  (SolidaryCreditorConsistency.model.gap (direct p) p.target ↔ claimants p = .competing) ∧
  (claimants p = .competing → answer p = .error .competingDemands)

theorem direct_read : directLaw p := by
  obtain ⟨w,valid⟩ := SolidaryCreditorConsistency.creditors_realizable (direct p)
    (by simp [SolidaryCreditorConsistency.model,direct,Surety.Moment.before])
  have route : w.route = claimants p := Eq.symm (valid.2 () p.target (.route (claimants p)) rfl)
  have bal : w.balance = answer p := by
    have eq := valid.1.2
    simp only [direct,route] at eq
    simpa [answer,PluralObligation.Account.start,PluralObligation.Account.remaining,
      PluralObligation.Account.received] using eq
  have eq : w = ⟨claimants p,answer p⟩ := by cases w; simp_all
  rw [eq] at valid
  refine ⟨valid,Iff.rfl,?_⟩
  intro h
  unfold answer
  rw [h]
  rfl

variable (i : Instruction v) (d : Cash v l.cut.day)
def ready :=
  claimants p = .competing ∧ submit l.cut.day i = some d ∧
  i.amount = p.amount ∧ d.lastDay ≤ i.asOf

theorem limits (ok : ready p i d) : d.principal ≤ BookCoDebtors.remaining x := by
  rw [(accepted ok.2.1).2.1,ok.2.2.1]
  exact p.within

def price (who : Fin m) (ok : ready p i d) :
    Assessment (DepositConsistency.History P Unit v l.cut.day) IncomeReading :=
  ⟨⟨d,⟨p.parties.member who,p.parties.opposite,(),BookCoDebtors.remaining x⟩,
    limits p i d ok,l.cut.day,i.yieldAmount⟩,⟨i.asOf,0⟩,⟨i.asOf,0⟩,i.reading⟩

def due (face : Nat) := face - d.credited i.asOf

def position (who : Fin m) (ok : ready p i d) :=
  d.groupPosition (direct p).history.opening (by
    simpa [direct,PluralObligation.Account.start,PluralObligation.Account.remaining,
      PluralObligation.Account.received] using limits p i d ok) i.asOf who

def deposited (balance : Nat) :=
  directLaw p ∧ answer p = .error .competingDemands ∧
  ∃ ok : ready p i d, route i.edition .money v i.basis = .ordinaryDeposit ∧
    balance + d.credited i.asOf = BookCoDebtors.remaining x ∧
    ∀ who, (position p i d who ok).1 = balance ∧
      (position p i d who ok).2 =
        (if DepositConsistency.location d i.asOf = .creditor then
          some ⟨who,p.amount⟩ else none) ∧
      ∃ w, Witness DepositConsistency.model (price p i d who ok) w ∧
        w.credited = d.credited i.asOf ∧ w.income = d.incomePaidTo i.asOf i.yieldAmount i.reading ∧
        (w.timely = true ↔ balance = 0) ∧
        (DepositConsistency.model.gap (price p i d who ok) () ↔
          DepositConsistency.location d i.asOf = .creditor ∧ i.reading = .legalRule ∧
          ¬ (i.edition = .sinceJune2018 ∧ v = .notary))

private theorem receipt (who : Fin m) (ok : ready p i d) :
    (position p i d who ok).2 =
        (if DepositConsistency.location d i.asOf = .creditor then
          some ⟨who,p.amount⟩ else none) := by
  have begun := Nat.le_trans d.ordered ok.2.2.2
  have amount := (accepted ok.2.1).2.1.trans ok.2.2.1
  cases phase : d.phase <;>
    simp [position,Entry.groupPosition,DepositConsistency.location,phase,Nat.not_lt.mpr begun,amount]
  all_goals split <;> simp_all

theorem deposit_exact (balance : Nat) :
    deposited p i d balance ↔ ready p i d ∧ balance = due i d (BookCoDebtors.remaining x) := by
  constructor
  · rintro ⟨_,_,ok,_,total,_⟩
    exact ⟨ok,by unfold due; omega⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨legal,_,edition⟩ := accepted ok.2.1
    have cap : d.credited i.asOf ≤ BookCoDebtors.remaining x := by
      rw [DepositConsistency.credit_matches]
      have h := limits p i d ok
      cases DepositConsistency.location d i.asOf <;> simp [DepositConsistency.credit,h]
    have directProof := direct_read p
    refine ⟨directProof,directProof.2.2 ok.1,ok,legal,Nat.sub_add_cancel cap,?_⟩
    intro who
    refine ⟨?_,receipt p i d who ok,?_⟩
    · simp [position,Entry.groupPosition,direct,PluralObligation.Account.start,
        PluralObligation.Account.remaining,PluralObligation.Account.received,due]
    obtain ⟨w,valid⟩ := DepositConsistency.deposit_realizable (price p i d who ok)
      (by simp [DepositConsistency.model,price,Moment.before])
    obtain ⟨sale,paid,_,timely,income⟩ := valid.1
    have eq : w.credited = d.credited i.asOf := paid.trans (DepositConsistency.credit_matches _ _).symm
    refine ⟨w,valid,eq,income.trans (DepositConsistency.income_matches _ _ _ _).symm,?_,?_⟩
    · rw [timely,sale,eq]
      simp [price,Sale.priceRubles,due]
      omega
    · rw [← edition]
      exact Iff.rfl

def post : Option Nat := do
  let last ← submit l.cut.day i
  if claimants p = .competing ∧ i.amount = p.amount ∧ last.lastDay ≤ i.asOf then
    some (BookCoDebtors.remaining x - last.credited i.asOf)
  else none

theorem post_exact (balance : Nat) :
    post p i = some balance ↔ ∃ last, deposited p i last balance := by
  constructor
  · intro test
    unfold post at test
    cases h : submit l.cut.day i with
    | none => simp [h] at test
    | some last =>
      simp only [h,Option.bind_eq_bind,Option.bind] at test
      split at test
      · rename_i checks
        exact ⟨last,(deposit_exact _ _ _ _).mpr
          ⟨⟨checks.1,h,checks.2⟩,(Option.some.inj test).symm⟩⟩
      · contradiction
  · rintro ⟨last,proof⟩
    obtain ⟨⟨conflict,yes,amount,day⟩,rfl⟩ := (deposit_exact _ _ _ _).mp proof
    simp [post,yes,conflict,amount,day,due]

end Obligations.Audit.BookLodging
