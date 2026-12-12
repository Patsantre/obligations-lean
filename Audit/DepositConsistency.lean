import Obligations.Deposit
import Obligations.Consistency

namespace Obligations.Audit.DepositConsistency
open Deposit Consistency

inductive Location where
  | beforeLodging | held | creditor | debtor
  deriving DecidableEq

def location (d : Entry .money venue lodged) (day : Nat) : Location :=
  if day < lodged then .beforeLodging else match d.phase with
    | .collected paid _ => if paid ≤ day then .creditor else .held
    | .returned refunded _ => if refunded ≤ day then .debtor else .held
    | _ => .held

def credit (place : Location) (amount : Nat) : Nat :=
  match place with
  | .held | .creditor => amount
  | _ => 0

def income (place : Location) (edition : Edition) (venue : Venue) (r : IncomeReading)
    (amount : Nat) : Option (Payee × Nat) :=
  match place with
  | .debtor => some (.debtor,amount)
  | .creditor => if r = .sarbashProposal ∨ (edition = .sinceJune2018 ∧ venue = .notary)
    then some (.creditor,amount) else none
  | _ => none

theorem credit_matches (d : Entry .money venue lodged) (day : Nat) :
    d.credited day = credit (location d day) d.principal := by
  by_cases early : day < lodged
  · simp [location,early,Entry.credited,SubstitutePerformance.DepositOutcome.creditVisible,
      Nat.not_le_of_lt early,credit]
  · have begun := Nat.le_of_not_lt early
    cases phase : d.phase <;>
      simp [Entry.credited,Entry.outcome,SubstitutePerformance.DepositOutcome.creditVisible,
        location,phase,early,begun,credit]
    all_goals split <;> simp_all [credit,Nat.not_le_of_lt]

theorem income_matches (d : Entry .money venue lodged) (day amt : Nat) (r : IncomeReading) :
    d.incomePaidTo day amt r = income (location d day) d.edition venue r amt := by
  by_cases early : day < lodged
  · cases phase : d.phase <;> simp [location,early,Entry.incomePaidTo,phase,income]
    all_goals omega
  · cases phase : d.phase <;> simp [location,early,Entry.incomePaidTo,phase,income]
    all_goals rename_i paid ordered
    all_goals by_cases visible : paid ≤ day <;> simp [visible,income]

/-- После выдачи или возврата любое повторное распоряжение средствами
отклоняется, включая попытку выдать деньги другой стороне. -/
theorem payout_final (d : Entry asset venue lodged) (day : Nat) (event : Event)
    (ordered : d.lastDay ≤ day) (movement : event ≠ .notifyCreditor)
    (terminal : (∃ t ht, d.phase = .collected t ht) ∨ (∃ t ht, d.phase = .returned t ht)) :
    d.step day event = .error .alreadyPaidOut := by
  rcases terminal with ⟨t,ht,phase⟩ | ⟨t,ht,phase⟩ <;>
    cases event <;> simp_all [Entry.step,bind,Except.bind,pure,Except.pure] <;> rfl

structure History (P I : Type) (venue : Venue) (lodged : Nat) where
  entry : Entry .money venue lodged
  sale : Sale P I
  withinPrice : entry.principal ≤ sale.priceRubles
  deadline : Nat
  yieldAmount : Nat

inductive Finding (P I : Type) where
  | price (claim : Option (Obligation P (SaleAct I)))
  | timely (value : Bool)
  | income (recipient : Option (Payee × Nat))

structure Outcome (P I : Type) where
  sale : Sale P I
  credited : Nat
  timely : Bool
  income : Option (Payee × Nat)

def model : Model (History P I venue lodged) IncomeReading Unit Unit (Finding P I) (Outcome P I) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let h := a.history
    let place := location h.entry a.cut.day
    o.sale = h.sale ∧ o.credited = credit place h.entry.principal ∧
    o.credited ≤ o.sale.priceRubles ∧
    (o.timely = true ↔ lodged ≤ h.deadline ∧ o.credited = o.sale.priceRubles) ∧
    o.income = income place h.entry.edition venue a.reading h.yieldAmount
  derives a _ _ f :=
    let h := a.history
    match f with
    | .price c => c = h.entry.priceClaim h.sale h.withinPrice a.cut.day
    | .timely b => b = h.entry.priceCondition h.sale h.deadline a.cut.day
    | .income p => p = h.entry.incomePaidTo a.cut.day h.yieldAmount a.reading
  satisfies o _ f := match f with
    | .price c => c = Money.paymentDuty o.sale.buyer o.sale.seller SaleAct.pay (o.sale.priceRubles - o.credited)
    | .timely b => b = o.timely
    | .income p => p = o.income
  gap a _ := location a.history.entry a.cut.day = .creditor ∧ a.reading = .legalRule ∧
    ¬ (a.history.entry.edition = .sinceJune2018 ∧ venue = .notary)

theorem deposit_realizable : JointlyRealizable (model (P := P) (I := I) (venue := venue) (lodged := lodged)) := by
  intro a _
  let h := a.history
  let day := a.cut.day
  let d := h.entry
  have cap : d.credited day ≤ h.sale.priceRubles := by
    rw [credit_matches]
    cases location d day <;> simp [credit,h.withinPrice,d]
  refine ⟨⟨h.sale,d.credited day,d.priceCondition h.sale h.deadline day,
    d.incomePaidTo day h.yieldAmount a.reading⟩,
    ⟨rfl,credit_matches _ _,cap,?_,income_matches _ _ _ _⟩,?_⟩
  · change d.priceCondition h.sale h.deadline day = true ↔ _
    simp [Entry.priceCondition,d,h,day] at *
    omega
  · intro _ _ f proof
    cases f <;> exact proof

theorem deposit_compatible : Compatible (model (P := P) (I := I) (venue := venue) (lodged := lodged)) :=
  joint_implies_compatible _ deposit_realizable

end Obligations.Audit.DepositConsistency
