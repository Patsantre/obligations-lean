import Audit.BookRecourseCutsForm
namespace Obligations.Audit.BookRecourseCuts
open PluralObligation BookSolidaryCuts BookLossShare Recourse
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
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n grounds count : Nat}
variable (x : BookSharedMatrix.Entry n 1) (xs : List (BookSharedMatrix.Entry n 1))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector n) (s : Series n grounds count)
variable (asks : Requests n grounds) (u : Case n (sumMembers n r)) (q : Nat)

def shared :=
  BookSolidaryCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks ∧
  consequences (events s.log) u q ∧ ∃ b, enough u b

def check :=
  BookSolidaryCuts.check delta f g a m mail gs x xs detail prices limit i day r s asks && ready (events s.log) u q

local notation "Prior" => BookSolidaryCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks u q
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r s asks u q

theorem history (h : Prior) :
    BookDemand.valid (opening n (sumMembers n r)) (events s.log) := by
  obtain ⟨_,_,z,_,e,p,_⟩ := h
  have law : (BookJointBasis.grounds z.whole z.debt).regime = .solidary := (Prod.mk.inj e).1
  exact (certifiedExact _ _ _ law).mp p.1

theorem decision105 : Run = true ↔ Sheet := by
  rw [check,Bool.and_eq_true,BookSolidaryCuts.decision105 part objected intact yes seq,shared]
  exact and_congr_right fun h => readyExact _ _ _ (history part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks h)

theorem payer105 (h : Sheet) (w : BookSharedMatrix.Entry n 1) (mem : w ∈ x :: xs) :
    w.paid u.payer 0 = sumMembers n (fun j => w.paid j 0) := by
  have eq := h.1.2.1 w mem
  have paid := (consequencesExact _ _ _ (history part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks h.1)).mp h.2.1
  exact (eq _).trans (paid.1.trans ((byDebtor _).symm.trans
    (congrArg (sumMembers n) (funext eq).symm)))

theorem fixed105 :
    (Run && fixed u) = true ↔ Sheet ∧ ∃ b, enough u b ∧ ∀ c, enough u c → cost u c = cost u b := by
  rw [Bool.and_eq_true,decision105 part objected intact yes seq,fixedExact]

theorem amount105 (j : Fin n) (t : Nat) :
    (Run && allows u j t) = true ↔ Sheet ∧ ∃ b, enough u b ∧ b j = t := by
  rw [Bool.and_eq_true,decision105 part objected intact yes seq,allowsExact]

theorem balance105 (h : Sheet) :
    (∀ j, (finalAccount (events s.log) u q).claimAmount j = 0) ∧
    ∃ b, enough u b ∧ ∀ v ∈ u.receipts,
      sumMembers n (cost u b) = sumMembers n r ∧
      sumMembers n (net u.division u.failed u.loss v u.payer b) + sumMembers n v +
        cost u b u.payer = sumMembers n r ∧
      net u.division u.failed u.loss v u.payer b u.failed = 0 := by
  obtain ⟨b,k⟩ := h.2.2
  refine ⟨h.2.1.1,b,k,fun v m => ?_⟩
  obtain ⟨a,c,d,_⟩ := balanceAt u b k v m
  exact ⟨a,c,d⟩

theorem short105 (h : Prior) (miss : ¬ complete (events s.log) u.payer q (sumMembers n r))
    (terms : Option (Fin n → List BookLossShare.Act)) :
    settle (finalAccount (events s.log) u q) u.division u.payer (recovery u) terms = .pending :=
  short _ _ _ (history part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r s asks h) miss terms

end Obligations.Audit.BookRecourseCuts
