import Audit.BookPenaltyCutsJob
namespace Obligations.Audit.BookPenaltyCuts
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

def delay (s : Exchange U V) (journal : Journal) (file : BookLodgeTrace.File) (key : K)
    (c : Case K) : Incident K U :=
  ⟨key,s.customer,s.provider,.contract,fun d => if vendor s journal file d = 0 then none
    else some (vendor s journal file d),c.liability⟩

def inWindow (file : BookLodgeTrace.File) (c : Case K) :=
  (rows c).all fun z =>
    decide (1 < z.period.firstDay ∧ file.lodged ≤ z.period.firstDay ∧
      z.period.firstDay ≤ z.day ∧ z.day ≤ file.asOf)

local notation "I" => delay s journal file key c

def shared := BookAccessoryCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources ∧
  inWindow file c = true ∧ consistent c key I

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources c
local notation "Run" => BookExchangeCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal

theorem decision105 : (Run && (inWindow file c && test c key I)) = true ↔ Sheet := by
  simp only [Bool.and_eq_true,BookAccessoryCuts.decision105 part objected intact yes seq
    delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal key sources,
    exactTest c key I rfl rfl,shared]

theorem base105 (h : Sheet) (z : BookForfeit.Record) (hz : z ∈ rows c) (d : Nat)
    (a : z.period.firstDay ≤ d) (b : d ≤ z.day) (k : Nat) :
    pass s (rules .proportional) (view journal file d) d .provider k ↔
      0 < k ∧ k ≤ ((delay s journal file key c).breachOn d).getD 0 := by
  have u := h.2.1
  simp only [inWindow,List.all_eq_true,decide_eq_true_eq] at u
  obtain ⟨w,_,_,v⟩ := u z hz
  rw [(h.1.1.2.2.2.1 d (Nat.lt_of_lt_of_le w a) (Nat.le_trans b v)).1 k]
  by_cases e : vendor s journal file d = 0 <;> simp [delay,e]

theorem range105 (h : Sheet) (k : Nat) :
    (∃ m, exercise c key I m ∧ explains c.selected.origin c.hearing k) ↔
    bottom c.selected.origin c.hearing ≤ k ∧ k ≤ top c.selected.origin c.hearing :=
  awardAt c key I h.2.2 k

theorem forecast105 (h : Sheet) (paid out : Nat) :
    (∃ m k, exercise c key I m ∧ explains c.selected.origin c.hearing k ∧
      max k c.hearing.loss - paid = out) ↔
    max (bottom c.selected.origin c.hearing) c.hearing.loss - paid ≤ out ∧
      out ≤ max (top c.selected.origin c.hearing) c.hearing.loss - paid :=
  forecast c key I h.2.2 paid out

end Obligations.Audit.BookPenaltyCuts
