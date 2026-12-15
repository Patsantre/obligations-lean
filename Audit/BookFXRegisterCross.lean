import Audit.BookFXRegisterProfiles
namespace Obligations.Audit.BookFXRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)


open CurrencyClause
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

theorem profiles105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) :
    (result x.2).1 ≠ (result x.2).2 ↔ proper w.2 ∧
      (localBank w.2 ∨ ∃ d, w.2.transfer.creditedToCreditorBank = some d ∧
        answer .sarbash w.2.terms d ≠ answer .plenum54 w.2.terms d) := by
  rw [(((together105 ..).mp h).2 w mem).2,diverge]

theorem variation105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) :
    conditional (result x.2) none ↔ proper w.2 ∧ localBank w.2 ∧
      ∃ i j, inside w.2.window i ∧ inside w.2.window j ∧
        answer .sarbash w.2.terms i ≠ answer .sarbash w.2.terms j := by
  rw [(((together105 ..).mp h).2 w mem).2,conditionalExact,variation]

theorem amount105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (u : DebtUnit) (e : Evidence) (n : Nat) (nz : n ≠ 0) (eq : w.2.terms = indexed e u n)
    (y : Nat) (pos : 0 < y) :
    conditional (result x.2) (some (.pay .rubles y pos)) ↔ proper w.2 ∧ localBank w.2 ∧
      ∀ d, inside w.2.window d → ∃ rate : Rate, e.official u d = .centralBank rate ∧
        n*rate.paymentUnits = y*rate.debtUnits := by
  rw [(((together105 ..).mp h).2 w mem).2,conditionalExact,eq,constantRate _ _ _ _ nz _ pos]

theorem bridge105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (q : Quote) (d : Nat) (fixed : conditional (result x.2) (some q))
    (credit : w.2.transfer.creditedToCreditorAccount = some d) (day : inside w.2.window d) :
    (result x.2).2 = .dated d q ↔ answer .sarbash w.2.terms d = answer .plenum54 w.2.terms d := by
  rw [(((together105 ..).mp h).2 w mem).2] at fixed ⊢
  exact bridge _ _ _ fixed credit day

end Obligations.Audit.BookFXRegister
