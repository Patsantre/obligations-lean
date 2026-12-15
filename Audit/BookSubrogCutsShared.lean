import Audit.BookSubrogCutsJob
namespace Obligations.Audit.BookSubrogCuts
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
local notation "Sheet" => BookPenaltyCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c
local notation "Run" => BookExchangeCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal

variable (y : Nat) (rs : List RecipientPayment.AmountOnDay) (report : Report U) (lo hi : Nat)
local notation "Base" => BookSuretyCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y

def shared := Base ∧ joint b key s.customer s.provider Price c rs report y I lo hi

theorem decision105 :
    (((Run && (inWindow file c && test c key I)) &&
      (b.terms.selects key s.customer s.provider &&
        accepts b key s.customer s.provider c.day Price c y)) &&
      scan b key s.customer s.provider Price c rs report y lo hi) = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y rs report lo hi := by
  rw [Bool.and_eq_true,BookSuretyCuts.decision105 part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y,shared]
  constructor
  · rintro ⟨h,w⟩
    exact ⟨h,(scanExact b key s.customer s.provider Price c rs report y I lo hi h.2.2.1
      ((BookGuarantor.selection ..).mpr h.2.1) h.1.2.2).mp w⟩
  rintro ⟨h,w⟩
  exact ⟨h,(scanExact b key s.customer s.provider Price c rs report y I lo hi h.2.2.1
    ((BookGuarantor.selection ..).mpr h.2.1) h.1.2.2).mpr w⟩

local notation "Q" => Surety.RecoveryFile.unreimbursed (before b key s.customer s.provider Price rs) c.day

theorem interval105 (h : shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c b y rs report lo hi) :
    ∃ k p, lo ≤ p ∧ p ≤ hi ∧
      BookSuretyCuts.lower b key c.day c ≤ k ∧ k ≤ BookSuretyCuts.upper b key c.day c ∧
      let total := remainder b key Price c k
      low report total Q ≤ p ∧ p ≤ high report total Q y ∧
      ∀ q, BookSubrogCuts.explains report total Q y q ↔
        low report total Q ≤ q ∧ q ≤ high report total Q y := by
  obtain ⟨base,_,m,k,p,e,w,g,_,a,z,t,_⟩ := h
  have j := (BookPenaltyCuts.awardAt _ _ _ base.1.2.2 k).mp ⟨m,e,w⟩
  obtain ⟨_,l,u⟩ := (ledgerExact b key c.day c k).mp ⟨j,g⟩
  obtain ⟨v,f,d⟩ := (exactPayment ..).mp t
  refine ⟨k,p,a,z,l,u,f,d,?_⟩
  intro q
  rw [exactPayment,and_iff_right v]

end Obligations.Audit.BookSubrogCuts
