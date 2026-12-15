import Audit.BookTransferLogInput
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)

def place (a : Moment) : List Moment → List Moment
  | [] => [a]
  | t::ts => if through a t then a::t::ts else t::place a ts

def sort : List Moment → List Moment
  | [] => []
  | t::ts => place t (sort ts)

def ordered : List Moment → Prop
  | [] => True
  | t::ts => (∀ v ∈ ts, through t v) ∧ ordered ts

theorem inserted (t a : Moment) (xs : List Moment) :
    t ∈ place a xs ↔ t = a ∨ t ∈ xs := by
  induction xs with
  | nil => simp [place]
  | cons b xs ih =>
    rw [place]
    split <;> simp [ih,or_left_comm]

theorem order (ts : List Moment) : ordered (sort ts) := by
  have keep (a : Moment) (ys : List Moment) (h : ordered ys) : ordered (place a ys) := by
    induction ys with
    | nil => simp [ordered,place]
    | cons t ts ih =>
      rw [place]
      split
      · next atime =>
        refine ⟨?_,h⟩
        intro v m
        rcases List.mem_cons.mp m with rfl|n
        · exact atime
        exact trans atime (h.1 v n)
      next later =>
        refine ⟨?_,ih h.2⟩
        intro v m
        rcases (inserted ..).mp m with rfl|n
        · exact flip later
        exact h.1 v n
  induction ts with
  | nil => trivial
  | cons a xs ih => exact keep a _ ih

theorem sorted_mem (v : Moment) (ts : List Moment) : v ∈ sort ts ↔ v ∈ ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [sort,inserted,ih]

def marks (xs : List Row) := sort ((xs.filter visible).map stamp)
def timeline (xs : List Row) :=
  (marks xs).map (state xs) ++ [state xs actual.cut]

theorem marked (xs : List Row) (v : Moment) :
    v ∈ marks xs ↔ ∃ r ∈ xs, visible r = true ∧ stamp r = v := by
  simp only [marks,sorted_mem,List.mem_map,List.mem_filter,and_assoc]

theorem origin (xs : List Row) (z : Credit) (m : z ∈ timeline xs) :
    ∃ t, through t actual.cut ∧ z = state xs t := by
  rcases (ChoiceLossBook.mem_append ..).mp m with h|h
  · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,_,yes,rfl⟩ := (marked ..).mp mem
    exact ⟨_,(of_decide_eq_true yes).1,rfl⟩
  simp at h
  exact ⟨_,self _,h⟩

end Obligations.Audit.BookTransferLog
