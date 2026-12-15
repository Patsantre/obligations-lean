import Audit.BookEnumerateBuild
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open BookBasis
variable {K : Type} {V : K → Type} [∀ k, DecidableEq (V k)]

def sameRow (ks : List K) (x y : Report K V) :=
  ks.all fun k => decide (x k = y k)

theorem sameRow_exact (ks : List K) (x y : Report K V)
    (separate : ∀ k, k ∈ ks ∨ (x k = none ∧ y k = none)) :
    sameRow ks x y = true ↔ x = y := by
  simp only [sameRow,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro yes
    funext k
    rcases separate k with b | ⟨a,c⟩
    · exact yes k b
    exact a.trans c.symm
  exact fun eq _ _ => congrFun eq _

def absent (ks : List K) (xs ys : List (Report K V)) :=
  xs.filter fun x => !(ys.any fun y => sameRow ks x y)

theorem absent_exact (ks : List K) (all : ∀ k, k ∈ ks)
    (xs ys : List (Report K V)) (x : Report K V) :
    x ∈ absent ks xs ys ↔ x ∈ xs ∧ x ∉ ys := by
  have eq (y : Report K V) := sameRow_exact ks x y (fun k => Or.inl (all k))
  rw [absent,List.mem_filter]
  have h : (ys.any fun y => sameRow ks x y) = true ↔ x ∈ ys := by
    rw [List.any_eq_true]
    exact ⟨fun ⟨y,b,g⟩ => (eq y).mp g ▸ b,fun b => ⟨x,b,(eq x).mpr rfl⟩⟩
  cases e : (ys.any fun y => sameRow ks x y) <;> simp [← h,e]

def included (ks : List K) (xs ys : List (Report K V)) :=
  xs.all fun x => ys.any fun y => sameRow ks x y

theorem included_exact (ks : List K) (all : ∀ k, k ∈ ks)
    (xs ys : List (Report K V)) :
    included ks xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  have eq (x y : Report K V) := sameRow_exact ks x y (fun k => Or.inl (all k))
  simp only [included,List.all_eq_true,List.any_eq_true,eq]
  exact ⟨fun h x b => by obtain ⟨y,c,rfl⟩ := h x b; exact c, fun h x b => ⟨x,h x b,rfl⟩⟩

def verify (ks : List K) (expected proposed : Paragraph → List (Report K V)) :=
  ParagraphReview.paragraphs.all fun q =>
    included ks (expected q) (proposed q) && included ks (proposed q) (expected q)

theorem verify_exact (ks : List K) (all : ∀ k, k ∈ ks)
    (expected proposed : Paragraph → List (Report K V)) :
    verify ks expected proposed = true ↔ ∀ q f, f ∈ proposed q ↔ f ∈ expected q := by
  simp only [verify,List.all_eq_true,Bool.and_eq_true,included_exact ks all]
  constructor
  · intro h q f
    have t := h q (ParagraphReview.covers q)
    exact ⟨t.2 f,t.1 f⟩
  exact fun h q _ => ⟨fun f => (h q f).mpr,fun f => (h q f).mp⟩

end Obligations.Audit.BookEnumerate
