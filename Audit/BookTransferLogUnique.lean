import Audit.BookTransferLogRecourse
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

open IndependentGuarantee.Variation hiding Moment

theorem lookup (xs : List Back) (id : String) :
    match xs.lookup id with
    | some v => (id,v) ∈ xs
    | none => ∀ v, (id,v) ∉ xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨k,a⟩ := a
    by_cases h : id = k
    · subst k; simp
    have ne : (id == k) = false := by simp [h]
    rw [List.lookup_cons,ne]
    cases val : xs.lookup id <;> simp [val,h] at ih ⊢ <;> exact ih

def once : List Back → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ once xs

theorem gathered (xs : List Back) (ys : List Refund) (t : Moment)
    (le : through t actual.cut) (ok : admitted (merge xs ys)) :
    ∃ out, gather t xs [] = .ok out ∧ once out ∧
      ∀ a, a ∈ out ↔ a ∈ xs ∧ through a.2.atTime t := by
  let seenAt := fun a : Back => through a.2.atTime t
  have good (a : Back) (m : a ∈ xs) (ht : seenAt a) :
      left a ∈ merge xs ys ∧ visible (left a) = true :=
    ⟨List.mem_append_of_mem_left _ (List.mem_map_of_mem left m),
      decide_eq_true ⟨trans ht le,Or.inl rfl⟩⟩
  have go (todo seen : List Back) (clean : once seen)
      (sub : ∀ a ∈ todo, a ∈ xs)
      (inv : ∀ a ∈ seen, a ∈ xs ∧ seenAt a) :
      ∃ out, gather t todo seen = .ok out ∧ once out ∧
        ∀ a, a ∈ out ↔ a ∈ seen ∨ (a ∈ todo ∧ seenAt a) := by
    induction todo generalizing seen with
    | nil => exact ⟨seen,rfl,clean,by simp⟩
    | cons a more ih =>
      have ma := sub a (.head _)
      have tail := fun b (mb : b ∈ more) => sub b (.tail _ mb)
      rw [advance]
      by_cases test : seenAt a
      · rw [if_pos test]
        have info := lookup seen a.1
        cases found : seen.lookup a.1 with
        | none =>
          rw [found] at info
          have fresh : a ∉ seen := info a.2
          have next : ∀ b ∈ a::seen, b ∈ xs ∧ seenAt b := by
            intro b m
            rcases List.mem_cons.mp m with rfl|m
            · exact ⟨ma,test⟩
            exact inv b m
          obtain ⟨out,eq,unique,mem⟩ := ih (a::seen) ⟨fresh,clean⟩ tail next
          refine ⟨out,eq,unique,?_⟩
          intro b
          rw [mem,List.mem_cons,List.mem_cons]
          by_cases e : b = a
          · subst b; simp [test]
          simp [e]
        | some v =>
          rw [found] at info
          have old : (a.1,v) ∈ seen := info
          have priorRow := inv _ old
          have one := good _ priorRow.1 priorRow.2
          have two := good a ma test
          have equal := (ok _ one.1 one.2).2 _ two.1 two.2 rfl (.inl rfl)
          have value : v = a.2 := Sum.inl.inj (congrArg Prod.snd equal)
          subst v
          obtain ⟨out,eq,unique,mem⟩ := ih seen clean tail inv
          refine ⟨out,by simpa using eq,unique,?_⟩
          intro b
          rw [mem,List.mem_cons]
          by_cases e : b = a
          · subst b; exact iff_of_true (.inl old) (.inl old)
          simp [e]
      rw [if_neg test]
      obtain ⟨out,eq,unique,mem⟩ := ih seen clean tail inv
      refine ⟨out,eq,unique,?_⟩
      intro b
      rw [mem,List.mem_cons]
      by_cases e : b = a
      · subst b; simp [test]
      simp [e]
  obtain ⟨out,h,u,m⟩ := go xs [] trivial (fun _ m => m) (by simp)
  exact ⟨out,h,u,by simpa [seenAt] using m⟩

end Obligations.Audit.BookTransferLog
