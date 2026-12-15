import Audit.BookCoherenceCompact
namespace Obligations.Audit.BookCoherence
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile)
local notation "D" => data refs p
local notation "Col" => IdentityCompact.Column (K := K) refs
local notation "Val" => IdentityCompact.Cell refs (data refs p)

variable (scope : Assessment H Unit → Prop)
local notation "Req" => Subtype scope × I

def preserves (b c : Assessment H Unit) :=
  ∀ i, (D).active i (assess b r) = true →
    (D).active i (assess c r) = true ∧
    inputs refs D (assess b r) (index refs i) = inputs refs D (assess c r) (index refs i)

def directed :=
  ∀ b, scope b → ∀ c, scope c → ∃ d, scope d ∧ preserves refs p r b d ∧ preserves refs p r c d

theorem upper (joint : directed refs p r scope) (base : ∃ b, scope b)
    (xs : List (Req)) : ∃ d, scope d ∧ ∀ q ∈ xs, preserves refs p r q.1.val d := by
  induction xs with
  | nil =>
    obtain ⟨b,h⟩ := base
    exact ⟨b,h,by simp⟩
  | cons q xs ih =>
    obtain ⟨b,h,keep⟩ := ih
    obtain ⟨d,hd,left,right⟩ := joint _ q.1.property b h
    refine ⟨d,hd,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl | m
    · exact left
    intro i on
    obtain ⟨active,e⟩ := keep u m i on
    obtain ⟨act,f⟩ := right i active
    exact ⟨act,e.trans f⟩

theorem directed_iff (joint : directed refs p r scope) (fallback : Outcome K V) :
    uniform refs p tag r scope ↔ works refs p scope r := by
  refine ⟨pointwise refs p tag r scope,?_⟩
  rintro ⟨ok,good⟩
  apply (compact ..).mpr
  refine ⟨ok,?_⟩
  intro xs
  cases xs with
  | nil =>
    let o := IdentityCompact.combine refs D fallback (fun _ => none)
    exact ⟨fun k => o k.1,by simp⟩
  | cons q xs =>
    obtain ⟨d,hd,keep⟩ := upper refs p r scope joint ⟨_,q.1.property⟩ (q::xs)
    obtain ⟨o,x,h⟩ := (IdentityCompact.whole refs D (assess d r) (domain scope r)).mp
      (good (assess d r) ⟨hd,rfl⟩)
    refine ⟨fun k => IdentityCompact.combine refs D o x k.1,?_⟩
    intro u m on
    obtain ⟨act,e⟩ := keep u m u.2 on
    obtain ⟨y,eq,w,ext⟩ := h u.2 trivial act
    exact ⟨y,eq,e.symm ▸ w,ext⟩

end Obligations.Audit.BookCoherence
