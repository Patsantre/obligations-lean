import Audit.BookExchangeCutsDuty
namespace Obligations.Audit.BookExchangeCuts
open ReciprocalPerformance BookSynallagma
open PerformanceTerm ConditionalPerformance UnilateralExercise
open BookLodgeTrace BookLodging Deposit BookCreditorCuts
open SolidaryCreditors BookPriorityClaim
open PluralObligation BookMatrix
open BookNamedBond (Scenario consistent)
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

variable {P A : Type} {contract : Agreement P A}
variable (extra : List Trigger) (os : BookTriggerCuts.Log contract)

variable {U V : Type} (s : Exchange U V) (journal : Journal)

def aligned (s : Exchange U V) (journal : Journal) (file : BookLodgeTrace.File) (face : Nat) :=
  paid s journal (file.lodged-1) + face = s.count*s.unitPrice ∧
  paid s journal file.asOf = paid s journal (file.lodged-1)

def analysisAt (s : Exchange U V) (journal : Journal) (file : BookLodgeTrace.File) (face : Nat) :=
  (∀ k, file.lodged ≤ k → k ≤ file.asOf →
    remaining s (view journal file k) .customer k = face - BookDepositCuts.amount file k) ∧
  (∀ k, 1 < k → k ≤ file.asOf → rights s journal file k) ∧
  ∀ sent stop, 1 < sent → sent ≤ stop → stop ≤ file.asOf →
    (∀ c, compatible s journal file sent stop c ↔ 0 < c ∧ c ≤ ceiling s journal file sent stop) ∧
    (∀ u, whole s journal file sent stop u ↔ 0 < u ∧ u ≤ ceiling s journal file sent stop / s.unitPrice) ∧
    ∀ c, compatibleCut s (view journal file stop) stop c ∧ ¬ fits s journal file sent stop c ↔
      BookExchangeCuts.limit s journal file (pivot file sent stop) < c ∧
        c ≤ BookExchangeCuts.limit s journal file stop

theorem analyze (face : Nat) (q : Cash file.venue file.lodged) (ok : calculate file = some q)
    (h : aligned s journal file face) : analysisAt s journal file face := by
  refine ⟨?_,fun k l _ => rightsAt _ _ _ _ l,fun sent stop l o _ =>
    ⟨compatibleExact _ _ _ _ _ q ok l o,wholeExact _ _ _ _ _ q ok l o,missed _ _ _ _ _ q ok o⟩⟩
  intro k lo hi
  have x : paid s journal (file.lodged-1) ≤ paid s journal k :=
    BookClock.grows _ _ _ (by omega)
  have y : paid s journal k ≤ paid s journal file.asOf := BookClock.grows _ _ _ hi
  change s.count*s.unitPrice - paid s (view journal file k) k = _
  rw [money]
  obtain ⟨a,b⟩ := h
  omega

def shared :=
  BookTriggerCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os ∧
  aligned s journal file (sumMembers 1 r) ∧ analysisAt s journal file (sumMembers 1 r)

def check :=
  BookTriggerCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os &&
  decide (paid s journal (file.lodged-1) + sumMembers 1 r = s.count*s.unitPrice ∧
    paid s journal file.asOf = paid s journal (file.lodged-1))

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra os s journal

theorem decision105 : Run = true ↔ Sheet := by
  rw [check,Bool.and_eq_true,BookTriggerCuts.decision105 part objected intact yes seq,decide_eq_true_eq,shared]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨q,e,_⟩ := u.1.2.2.2.2.2.2
    exact ⟨u,h,analyze file s journal _ q e h⟩
  exact fun h => ⟨h.1,h.2.1⟩

theorem refusal105 (sent stop c : Nat) (l : 1 < sent) (o : sent ≤ stop) (u : stop ≤ file.asOf) :
    (Run && decide (0 < c ∧ c ≤ ceiling s journal file sent stop)) = true ↔
      Sheet ∧ compatible s journal file sent stop c := by
  rw [Bool.and_eq_true,decision105 part objected intact yes seq,decide_eq_true_eq]
  exact and_congr_right fun h => ((h.2.2.2.2 sent stop l o u).1 c).symm

theorem risk105 (h : Sheet) (sent stop c : Nat) (l : 1 < sent) (o : sent ≤ stop) (u : stop ≤ file.asOf) :
    compatibleCut s (view journal file stop) stop c ∧ ¬ fits s journal file sent stop c ↔
      BookExchangeCuts.limit s journal file (pivot file sent stop) < c ∧
        c ≤ BookExchangeCuts.limit s journal file stop :=
  (h.2.2.2.2 sent stop l o u).2.2 c

end Obligations.Audit.BookExchangeCuts
