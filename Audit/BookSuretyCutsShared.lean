import Audit.BookSuretyCutsJob
namespace Obligations.Audit.BookSuretyCuts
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
local notation "Sheet" => BookPenaltyCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c
local notation "Run" => BookExchangeCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal

def shared (y : Nat) :=
  Sheet ∧ (s.customer = b.terms.debtor ∧ s.provider = b.terms.creditor ∧
    (b.terms.scope = .specified key ∨ b.terms.scope = .allExistingAndFuture)) ∧
    possible b key s.customer s.provider c.day Price c I y

theorem decision105 (y : Nat) :
    ((Run && (inWindow file c && test c key I)) &&
      (b.terms.selects key s.customer s.provider &&
       accepts b key s.customer s.provider c.day Price c y)) = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y := by
  rw [Bool.and_eq_true,BookPenaltyCuts.decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c,
    Bool.and_eq_true,BookGuarantor.selection,shared]
  constructor
  · rintro ⟨h,z,w⟩
    exact ⟨h,z,(decision _ _ _ _ _ _ _ _ h.2.2 y).mp w⟩
  rintro ⟨h,z,w⟩
  exact ⟨h,z,(decision _ _ _ _ _ _ _ _ h.2.2 y).mpr w⟩

theorem release105 (y : Nat) (h : shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y) :
    ∃ m k, exercise c key I m ∧ explains c.selected.origin c.hearing k ∧
      reconciled b key c.day c k ∧
      let x := exposure b key s.customer s.provider c.day Price c.hearing.loss k
      y + b.loss.release b.terms.citizen x = x ∧
      (y < x ↔ BookGuarantor.protectedLoss b.loss b.terms.citizen ∧
        BookGuarantor.net b.loss.current < x ∧ BookGuarantor.net b.loss.current <
          BookGuarantor.net b.loss.original) := by
  obtain ⟨_,_,v,m,k,e,g,r,u⟩ := h
  refine ⟨m,k,e,g,r,?_,u.2.1⟩
  rw [← (support b key s.customer s.provider c.day Price c v k y).mp u]
  exact Nat.sub_add_cancel (Surety.releaseWithinExposure ..)

def changeWaiver {K P : Type} (b : Bond K P) (w : Bool) :=
  {b with loss := {b.loss with agreedWaiver := w}}

theorem waiver105 (y : Nat) (h : shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y)
    (citizen : b.terms.citizen = true) (w : Bool) :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c (changeWaiver b w) y := by
  obtain ⟨h,z,v,m,k,e,g,r,u⟩ := h
  refine ⟨h,z,v,m,k,e,g,r,?_⟩
  apply (support (changeWaiver b w) key s.customer s.provider c.day Price c v k y).mpr
  rw [← (support b key s.customer s.provider c.day Price c v k y).mp u]
  let x := exposure b key s.customer s.provider c.day Price c.hearing.loss k
  change x - ({b.loss with agreedWaiver := w} : Surety.Impairment).release b.terms.citizen x =
    x - b.loss.release b.terms.citizen x
  simp [Surety.Impairment.release,citizen]

end Obligations.Audit.BookSuretyCuts
