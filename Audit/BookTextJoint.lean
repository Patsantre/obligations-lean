import Audit.BookTextConduct
namespace Obligations.Audit.BookText

variable {P D H : Type}

variable (base : Content (Event P D) → Prop) (casesAt : H → P → D → Situation → Prop)

def additional (c : Content (Event P D)) :=
  ∃ h a d s, casesAt h a d s ∧ task a d s = c

def combined (c : Content (Event P D)) := base c ∨ additional casesAt c

def opposite : Content (Event P D) → Content (Event P D)
  | .perform e => .refrain e
  | .refrain e => .perform e

theorem internal : ¬ clash (additional casesAt) := by
  apply (possible _).mp
  refine ⟨policy, ?_⟩
  rintro _ ⟨_,a,d,s,_,rfl⟩
  exact all_six a d s

theorem conflict_exact :
    clash (combined base casesAt) ↔ clash base ∨
      ∃ h a d s, casesAt h a d s ∧ base (opposite (task a d s)) := by
  constructor
  · rintro ⟨e,b|x,c|y⟩
    · exact .inl ⟨e,b,c⟩
    · obtain ⟨h,a,d,s,k,t⟩ := y
      exact .inr ⟨h,a,d,s,k,by rw [t]; exact b⟩
    · obtain ⟨h,a,d,s,k,t⟩ := x
      exact .inr ⟨h,a,d,s,k,by rw [t]; exact c⟩
    · exact False.elim (internal casesAt ⟨e,x,y⟩)
  rintro (⟨e,b,c⟩|⟨h,a,d,s,k,t⟩)
  · exact ⟨e,.inl b,.inl c⟩
  cases eq : task a d s with
  | perform e =>
    rw [eq] at t
    exact ⟨e,.inr ⟨h,a,d,s,k,eq⟩,.inl t⟩
  | refrain e =>
    rw [eq] at t
    exact ⟨e,.inl t,.inr ⟨h,a,d,s,k,eq⟩⟩

open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
variable {I C E K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
variable (existing : World refs p T → Content (Event P D) → Prop)
  (examples : World refs p T → Subtype scope → P → D → Situation → Prop)

def extended :=
  BookGround.certified refs p tag r scope ∧
  ∃ w, BookGround.fits refs p tag r scope w ∧ ∃ observed, satisfies (combined (existing w) (examples w)) observed

theorem extension_exact :
    extended refs p tag r scope existing examples ↔
    BookGround.certified refs p tag r scope ∧
    ∃ w, BookGround.fits refs p tag r scope w ∧ ¬ clash (existing w) ∧
      ∀ h a d s, examples w h a d s → ¬ existing w (opposite (task a d s)) := by
  unfold extended
  simp only [possible, conflict_exact,not_or,not_exists,not_and]

theorem conservative (ok : ∀ w, BookGround.fits refs p tag r scope w → ∀ c, existing w c → Content.Respected policy c) :
    extended refs p tag r scope existing examples ↔ BookGround.certified refs p tag r scope := by
  refine ⟨And.left,fun good => ?_⟩
  obtain ⟨w,fit,_⟩ := good.2.2.2.2.2.1
  refine ⟨good,w,fit,policy,?_⟩
  rintro c (b|⟨_,a,d,s,_,rfl⟩)
  · exact ok w fit c b
  · exact all_six a d s

end Obligations.Audit.BookText
