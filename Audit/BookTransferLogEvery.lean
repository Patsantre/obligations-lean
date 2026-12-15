import Audit.BookTransferLogChronology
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

theorem latest (t : Moment) (ms : List Moment) :
    (∀ s ∈ ms, ¬ through s t) ∨
      ∃ u ∈ ms, through u t ∧ ∀ s ∈ ms, through s t → through s u := by
  induction ms with
  | nil => exact .inl (by simp)
  | cons a ms ih =>
    rcases ih with none|⟨u,um,ut,maximal⟩
    · by_cases le : through a t
      · refine .inr ⟨a,.head _,le,?_⟩
        intro b m l
        rcases List.mem_cons.mp m with rfl|m
        · exact self _
        exact False.elim (none _ m l)
      exact .inl (by simpa using And.intro le none)
    right
    by_cases old : through a t → through a u
    · refine ⟨u,.tail _ um,ut,?_⟩
      intro b m l
      rcases List.mem_cons.mp m with rfl|m
      · exact old l
      exact maximal _ m l
    have atime : through a t := by
      by_cases p : through a t
      · exact p
      exact False.elim (old (fun h => False.elim (p h)))
    refine ⟨a,.head _,atime,?_⟩
    intro b m l
    rcases List.mem_cons.mp m with rfl|m
    · exact self _
    exact trans (maximal _ m l) (flip (fun e => old (fun _ => e)))

theorem every (xs : List Row) (t : Moment) :
    state xs t = BookRecoup.start ∨ state xs t ∈ timeline xs := by
  have member (r : Row) (m : r ∈ xs) (h : visible r = true) : stamp r ∈ marks xs :=
    (marked ..).mpr ⟨r,m,h,rfl⟩
  rcases latest t (marks xs) with none|⟨u,um,ut,maximal⟩
  · have empty (k : Credit → Nat) : total (weight t k) xs = 0 := by
      apply zero
      intro r m
      exact if_neg (fun h => none _ (member r m h.1) h.2)
    left
    simp only [state,empty,BookRecoup.start]
  have same (k : Credit → Nat) : total (weight t k) xs = total (weight u k) xs := by
    apply ext
    intro r m
    have eq : (visible r = true ∧ through (stamp r) t) ↔
        (visible r = true ∧ through (stamp r) u) :=
      ⟨fun h => ⟨h.1,maximal _ (member r m h.1) h.2⟩,fun h => ⟨h.1,trans h.2 ut⟩⟩
    simp only [weight,eq]
  have eq : state xs t = state xs u := by simp only [state,same]
  right
  rw [eq]
  exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ um)

theorem coverage (xs : List Row) (f : Nat → Nat) (e : Nat) (init : f 0 = 0) :
    (∀ a ∈ timeline xs, BookRecoup.covers f e a) ↔
    ∀ t, through t actual.cut → BookRecoup.covers f e (state xs t) := by
  constructor
  · intro h t _
    rcases every xs t with eq|m
    · rw [eq]
      simp [BookRecoup.covers,BookRecoup.start,init]
    exact h _ m
  intro h a m
  obtain ⟨t,le,rfl⟩ := origin xs a m
  exact h t le

end Obligations.Audit.BookTransferLog
