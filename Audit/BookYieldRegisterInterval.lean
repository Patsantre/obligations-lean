import Audit.BookYieldRegisterCross
namespace Obligations.Audit.BookYieldRegister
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


open InterestForUse PaymentComponents
open CurrencyClause (Medium)
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

open BookFXRegister (conditional inside)

theorem conditionalPrice (w : Case) (q : BookFXRegister.Quote)
    (fixed : conditional (BookFXRegister.result w.1.2) (some q)) (d : Nat)
    (day : inside w.1.2.window d) : price w false d = some q := by
  obtain ⟨proper,localBank,common⟩ := (BookFXRegister.conditionalExact ..).mp fixed
  have k := (BookFXRegister.constantExact ..).mp common d day
  rw [BookFXRegister.quoteExact] at k
  have eq : BookFXRegister.line w.1.2 (profile false) =
      .openDate (BookFXRegister.curve .sarbash w.1.2.terms w.1.2.window) :=
    congrArg Prod.fst (BookFXRegister.within _ proper localBank)
  rw [← linked,eq]
  simp only [readPrice,BookFXRegister.curve,lookupExact]
  rw [if_pos ((BookFXRegister.datesExact ..).mpr day),← k]

def noneDue (v : Version) (n : Nat) : Posting :=
  let a := (debt v n).settle v.paid
  .booked 0 a.remaining a.unapplied

theorem inactive (v : Version) (later : Bool) (n d : Nat) (start : v.start ≤ d)
    (off : (regime v later).benchmark = none) :
    raised v later d = false ∧ post v later n d = noneDue v n := by
  have zero : UseInterestConsistency.accrued (history v later n) d = .ok 0 := by
    simp [UseInterestConsistency.accrued,history,off,Nat.not_lt_of_ge start,bind,Except.bind,pure,Except.pure]
  rw [post,zero]
  exact ⟨by simp [raised,active,off],rfl⟩

theorem stable105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (later : Bool) (u : Medium) (n : Nat) (pos : 0 < n)
    (fixed : conditional (BookFXRegister.result w.1.2) (some (.pay u n pos)))
    (start : w.2.start ≤ w.1.2.window.first) (off : (regime w.2 later).benchmark = none) :
    ∀ d, inside w.1.2.window d → result x false later d = some (u,false,noneDue w.2 n) := by
  intro d day
  have e := conditionalPrice w _ fixed d day
  rw [atPrice105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit
    h w mem false later d u n pos e]
  obtain ⟨a,b⟩ := inactive w.2 later n d (Nat.le_trans start day.1) off
  rw [a,b]

end Obligations.Audit.BookYieldRegister
