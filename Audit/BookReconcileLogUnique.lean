import Audit.BookReconcileLogRows
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
theorem lookup (xs : List Refund) (id : String) :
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

def once : List Refund → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ once xs


def agrees (ys : List Refund) :=
  ∀ a ∈ ys, ∀ b ∈ ys, a.1 = b.1 → a = b

theorem normalize (ys : List Refund) (h : agrees ys) :
    ∃ out, collect ys [] = .ok out.reverse ∧ once out ∧ ∀ a, a ∈ out ↔ a ∈ ys := by
  have go (todo seen : List Refund) (clean : once seen)
      (sub : ∀ a ∈ todo, a ∈ ys)
      (inv : ∀ a ∈ seen, a ∈ ys) :
      ∃ out, collect todo seen = .ok out.reverse ∧ once out ∧
        ∀ a, a ∈ out ↔ a ∈ seen ∨ a ∈ todo := by
    induction todo generalizing seen with
    | nil => exact ⟨seen,rfl,clean,by simp⟩
    | cons a more ih =>
      have ma := sub a (.head _)
      have tail := fun b (mb : b ∈ more) => sub b (.tail _ mb)
      rw [step]
      have info := lookup seen a.1
      cases found : seen.lookup a.1 with
      | none =>
        rw [found] at info
        have next : ∀ b ∈ a::seen, b ∈ ys := by
          intro b m
          rcases List.mem_cons.mp m with rfl|m
          · exact ma
          exact inv b m
        obtain ⟨out,eq,unique,mem⟩ := ih (a::seen) ⟨info a.2,clean⟩ tail next
        refine ⟨out,eq,unique,?_⟩
        intro b
        simp only [mem,List.mem_cons,or_assoc,or_left_comm]
      | some v =>
        rw [found] at info
        have old : (a.1,v) ∈ seen := info
        have same : v = a.2 := congrArg Prod.snd (h _ (inv _ old) a ma rfl)
        subst v
        obtain ⟨out,eq,unique,mem⟩ := ih seen clean tail inv
        refine ⟨out,by simpa using eq,unique,?_⟩
        intro b
        rw [mem,List.mem_cons]
        by_cases e : b = a
        · subst b; exact iff_of_true (.inl old) (.inl old)
        simp [e]
  obtain ⟨out,eq,u,m⟩ := go ys [] trivial (fun _ k => k) (by simp)
  exact ⟨out,eq,u,by simpa using m⟩

end Obligations.Audit.BookReconcileLog
