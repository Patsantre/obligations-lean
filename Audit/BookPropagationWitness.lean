import Audit.BookPropagationFull
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable [∀ k, DecidableEq (V k)]
variable (ids : List I) (keys : List K)

variable (rows : I → List (Report K V))

def overlay (x : Report K V) (o : Outcome K V) : Outcome K V :=
  fun k => (x k).getD (o k)

def candidates (start : Outcome K V) : List I → List (Outcome K V)
  | [] => [start]
  | i::tail => (rows i).bind fun x => candidates (overlay x start) tail

theorem cover (target : Outcome K V) (ok : ∀ i, fits rows i target)
    (start : Outcome K V) :
    ∃ o ∈ candidates rows start ids, (∀ i ∈ ids, fits rows i o) ∧
      ∀ k, start k = target k → o k = target k := by
  induction ids generalizing start with
  | nil => exact ⟨start,by simp [candidates],by simp,fun _ => id⟩
  | cons i tail ih =>
    obtain ⟨x,m,e⟩ := ok i
    obtain ⟨o,hit,w,keep⟩ := ih (overlay x start)
    refine ⟨o,?_,?_,?_⟩
    · rw [candidates]
      exact (Composition.member_bind ..).mpr ⟨x,m,hit⟩
    · intro j h
      rcases List.mem_cons.mp h with rfl | hj
      · refine ⟨x,m,?_⟩
        intro k v hv
        exact (keep k (by simp [overlay,hv,e k v hv])).trans (e k v hv)
      exact w j hj
    intro k hk
    apply keep
    cases hv : x k with
    | none => exact (by simp [overlay,hv,hk])
    | some v => simp [overlay,hv,e k v hv]

def verify (o : Outcome K V) :=
  ids.all fun i => (rows i).any fun x => keys.all fun k => matchesAt k (o k) x

theorem verify_exact (is : ∀ i, i ∈ ids) (ks : ∀ k, k ∈ keys) (o : Outcome K V) :
    verify ids keys rows o = true ↔ ∀ i, fits rows i o := by
  simp only [verify,List.all_eq_true,List.any_eq_true,matches_exact]
  constructor
  · intro h i
    obtain ⟨x,m,w⟩ := h i (is i)
    exact ⟨x,m,fun k => w k (ks k)⟩
  intro h i _
  obtain ⟨x,m,w⟩ := h i
  exact ⟨x,m,fun k _ => w k⟩

end Obligations.Audit.BookPropagation
