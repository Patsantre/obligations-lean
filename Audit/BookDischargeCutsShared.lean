import Audit.BookDischargeCutsJob
namespace Obligations.Audit.BookDischargeCuts
open BookWarningCuts
open BookSubrogCuts
open BookSuretyCuts
open BookPenaltyCuts
open BookAccessoryCuts Penalty
open Security BookExchangeCuts
open ReciprocalPerformance BookSynallagma
open PerformanceTerm ConditionalPerformance UnilateralExercise
open BookLodgeTrace BookLodging Deposit BookCreditorCuts
open SolidaryCreditors BookPriorityClaim
open PluralObligation BookMatrix
open BookNamedBond (Scenario)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : BookRemedies.File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n : Nat} (x : BookSharedMatrix.Entry 1 n) (xs : List (BookSharedMatrix.Entry 1 n))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector 1) (t : SolidaryCreditors.Terms n)
variable (pool : List (SolidaryCreditors.Demand n)) (primary priority : BookCreditorCuts.Log n)
variable (j : Fin n) (file : BookLodgeTrace.File)

variable {P A : Type} {contract : UnilateralExercise.Agreement P A}
variable (extra : List Trigger) (os : BookTriggerCuts.Log contract)

variable {U V : Type} (s : Exchange U V) (journal : Journal)

variable {K : Type} [DecidableEq K] {groups width : Nat}
variable (key : K) (sources : Sources K groups width)

variable (c : Case K)

variable [DecidableEq U] (b : Bond K U)
local notation "I" => delay s journal file key c
local notation "Price" => vendor s journal file c.day
local notation "Run" => BookExchangeCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal

variable (y : Nat) (report : Report U) (w : BookWarningCuts.File)
variable (facts : BookDischargeCuts.Facts K U) (demand : Nat)
local notation "Base" => BookWarningCuts.grounded part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w
local notation "Pmt" => BookWarningCuts.pair b key s.customer s.provider Price c.day w
local notation "Simple" => (((((Run && (inWindow file c && test c key I)) &&
      (b.terms.selects key s.customer s.provider &&
        accepts b key s.customer s.provider c.day Price c y)) &&
      scan b key s.customer s.provider Price c [] report y w.credit w.credit) &&
      (inspectOrder report y w.credit w.debtorCash b key s.customer s.provider Price c &&
       BookWarningCuts.check b key s.customer s.provider Price c.day w)) &&
     priceCheck file s journal key c w)

def shared := Base ∧ BookDischargeCuts.consistent facts Pmt b.loss c.day Price demand

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w facts demand

theorem decision105 :
    (Simple && BookDischargeCuts.check facts Pmt b.loss c.day Price demand) = true ↔ Sheet := by
  rw [Bool.and_eq_true,BookWarningCuts.grounded105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y report w,
    BookDischargeCuts.checkExact facts Pmt b.loss c.day Price demand (Nat.le_succ c.day),shared]

theorem principal105 (h : Sheet) :
    justified facts (Pmt).opening b.demand b.loss c.day Price demand ∧
    justified facts (BookChronology.first Pmt) b.demand b.loss (c.day+1)
      (Price-w.debtorCash) w.credit ∧
    ∃ a z, justified facts (Pmt).opening b.demand b.loss (c.day+1) Price a ∧
      BookChronology.due Pmt (Pmt).opening = .ok z ∧ min w.suretyCash a = min w.suretyCash z := by
  obtain ⟨base,_,_,_,out,run,pos,t⟩ := h
  obtain ⟨_,other,same,credit,_⟩ := base.1.2.2
  rw [run] at same
  cases same
  rw [← credit]
  exact exactAfter _ _ _ _ _ _ _ pos run t

theorem priority105 (h : Sheet) (a : Surety.Change.Amendment) (eff : a.effectiveOn ≤ c.day)
    (no : BookDischarge.approved (tranche facts (Pmt).opening).initial a c.day c.day = false)
    (cap : a.cappedIncreases = none) (eq : facts.change = some a) (paid : List Nat) (filed : Nat) :
    min (BookDischarge.reduce (parts (tranche facts (Pmt).opening) c.day) .unsecuredFirst paid).secured filed =
      min filed (min Price (a.revised.principal-BookDischarge.total paid)) :=
  h.2.2.2.1.2.2.1 a eq eff no cap paid filed

end Obligations.Audit.BookDischargeCuts
