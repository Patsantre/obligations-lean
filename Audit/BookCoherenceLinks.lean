import Audit.BookCoherenceSheet
namespace Obligations.Audit.BookCoherence.Filings
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookFiling
variable {T : Type} (c : BookFiling.Case) (r : Profile)

variable (group : History → T) (scope : History → Prop)

def marks (b : History) (_ : Field) := group b

def linked (b d : History) := group b = group d ∨ b.history = d.history

def selection (f : History → Nat) :=
  (∀ b, scope b → allowed (vary c b) (f b)) ∧
  ∀ b, scope b → ∀ d, scope d → linked group b d → f b = f d

theorem same_input (b d : History) :
    inputs (refs c) (db c) (assess b r) (index (refs c) .amount) =
    inputs (refs c) (db c) (assess d r) (index (refs c) .amount) ↔ b.history = d.history := by
  change filed (vary c b) = filed (vary c d) ↔ _
  rcases b with ⟨⟨a,u,v,h⟩,_,_,_⟩
  rcases d with ⟨⟨x,y,z,g⟩,_,_,_⟩
  simp [filed,evidence,vary]

theorem choices :
    uniform (refs c) (moving c) (marks group) r scope ↔ ∃ f, selection c group scope f := by
  rw [join_iff _ _ _ _ _ (fun _ => 0)]
  constructor
  · rintro ⟨_,o,fit,eq⟩
    have readAt := fun b hb => read c r b (o b) (fit b hb)
    refine ⟨fun b => o b (.inl .filedAmount),fun b hb => (readAt b hb).1,?_⟩
    rintro b hb d hd (same|same)
    · exact eq b hb d hd (.inl .filedAmount) same
    have h := eq b hb d hd (.inr (index (refs c) .amount)) ((same_input c r b d).mpr same)
    exact Option.some.inj ((readAt b hb).2.symm.trans (h.trans (readAt d hd).2))
  rintro ⟨f,ok,eq⟩
  refine ⟨fun b _ => legal c r b,fun b => chart c (f b),
    fun b hb => fits c r b _ (ok b hb),?_⟩
  rintro b hb d hd (k|s) e
  · have h := eq b hb d hd (.inl e)
    dsimp only
    rw [h]
  obtain ⟨k,i,hk⟩ := s
  subst k
  cases i with
  | repeatPayment => rfl
  | amount | net =>
    have h := eq b hb d hd (.inr ((same_input c r b d).mp e))
    dsimp only
    rw [h]

end Obligations.Audit.BookCoherence.Filings
