import Audit.BookCreditorCutsPay
namespace Obligations.Audit.BookCreditorCuts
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
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n : Nat} (x : BookSharedMatrix.Entry 1 n) (xs : List (BookSharedMatrix.Entry 1 n))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector 1) (t : SolidaryCreditors.Terms n)
variable (pool : List (SolidaryCreditors.Demand n)) (primary priority : Log n)
variable (j : Fin n) (many : 2 ≤ n) (d : Division n (sumMembers 1 r)) (cash : Nat) (p : Bool)

def shared :=
  BookSharedMatrix.branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r .several .solidary ∧
  (∀ w ∈ x :: xs, ∀ k, w.paid 0 k = if k = j then sumMembers 1 r else 0) ∧
  solution t p day j many d cash pool primary priority

def check :=
  BookSharedMatrix.qualify delta f g a m mail gs x xs detail prices limit i day r .several .solidary &&
  (((x :: xs).all fun w => BookSharedMatrix.every n fun k =>
    decide (w.paid 0 k = if k = j then sumMembers 1 r else 0)) &&
    (possible t pool primary priority p day j && decide (sumMembers 1 r ≤ cash)))

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j many d cash
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j cash

theorem decision105 : Run p = true ↔ Sheet p := by
  rw [check,Bool.and_eq_true,BookSharedMatrix.qualify105 part objected intact yes seq,
    Bool.and_eq_true,solutionExact t p day j many d cash pool primary priority,shared]
  simp only [List.all_eq_true,BookSharedMatrix.everyExact,decide_eq_true_eq]

theorem broader105 (h : Sheet false) : Sheet true := by
  obtain ⟨u,v,⟨ds,o,w⟩,s⟩ := h
  obtain ⟨q,c⟩ := (paid ..).mp w
  exact ⟨u,v,⟨ds,o,(paid ..).mpr ⟨expansion _ _ _ _ q,c⟩⟩,s⟩

theorem gap105 (h : Sheet true) :
    ¬ Sheet false ↔ ∀ ds, joint t pool primary priority ds →
      accepted t true day j ds many cash (sumMembers 1 r) →
      firstRoute t ds day = .one j ∧ direction t ds day = .competing := by
  constructor
  · intro no ds u v
    have e := (paid ..).mp v
    exact (gap ..).mp ⟨e.1,fun w => no ⟨h.1,h.2.1,⟨ds,u,(paid ..).mpr ⟨w,e.2⟩⟩,h.2.2.2⟩⟩
  rintro all ⟨_,_,⟨ds,u,v⟩,_⟩
  have e := (paid ..).mp v
  exact ((gap ..).mpr (all ds u ((paid ..).mpr ⟨expansion _ _ _ _ e.1,e.2⟩))).2 e.1

theorem balance105 (h : Sheet p) (w : BookSharedMatrix.Entry 1 n) (memb : w ∈ x :: xs)
    (ps : List (Fin n × Nat)) :
    w.paid 0 j = w.branch.2.amount ∧
    (∀ k, ((start n (sumMembers 1 r)).post j cash).claimAmount k = 0) ∧
    (internal j d ps).book.remaining = sumMembers n
      (fun k => (if k = j then 0 else d.amount k) - BookPriorityClaim.paidTo ps k) := by
  have eq := h.2.1 w memb j
  rw [if_pos rfl] at eq
  have s := h.2.2.2
  exact ⟨eq.trans (h.1.2.1 w memb).2,s.1,(s.2 ps).1.symm.trans
    (congrArg (sumMembers n) (funext (s.2 ps).2))⟩

theorem separate105 (h : Sheet p) (k : Fin n) (ne : j ≠ k) (later : Nat) :
    ∃ ds, joint t pool primary priority ds ∧ accepted t p day j ds many cash (sumMembers 1 r) ∧
      (active {t with deferredUntil := fun a => if a = k then later else t.deferredUntil a} ds day j ↔
        active t ds day j) := by
  obtain ⟨ds,o,v⟩ := h.2.2.1
  exact ⟨ds,o,v,personal _ _ _ _ _ ne later⟩

end Obligations.Audit.BookCreditorCuts
