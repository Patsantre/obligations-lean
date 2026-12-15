import Audit.BookEnumerateFlex
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r

open BookBasis
local notation "Ix" => fun q => index refs (q,())
variable (seed : Paragraph → Report K V)

def build (q : Paragraph) : List (Report K V) :=
  let i := (Ix) q
  if flexible (number refs i) then
    (outcomes (number refs i) ((F).args i) (inputs refs F S i)).map ((F).write (q,()))
  else [seed q]

def certified :=
  ∀ q, flexible (number refs ((Ix) q)) = false → issued refs t u r q (seed q)

theorem build_exact (valid : validAt refs T u r) (active : ∀ q, t.active (q,()) u = true)
    (ok : certified refs t u r seed) : lists refs t u r (build refs t u r seed) := by
  intro q f
  have v := valid (q,()) (active q)
  let i := (Ix) q
  cases h : flexible (number refs ((Ix) q)) with
  | true =>
    simp only [build,h,if_true,List.mem_map]
    exact exists_congr fun x => and_congr_left' (exact_outcomes (number refs i)
      ((F).args i) (inputs refs F S i) h v.1 x)
  | false =>
    have pin : LocalVariants.fixed (number refs i) = true := by
      rw [classification] at h
      simpa only [Bool.not_eq_false'] using h
    simp only [build,h,Bool.false_eq_true,if_false,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro rfl
      exact ok q h
    rintro ⟨x,wx,rfl⟩
    obtain ⟨y,wy,e⟩ := ok q h
    have same := LocalVariants.fixed_same (number refs i) pin ((F).args i)
      (inputs refs F S i) x y v.1 wx wy
    exact (v.2 x y wx wy same).trans e

theorem seed_exists (valid : validAt refs T u r) (active : ∀ q, t.active (q,()) u = true) :
    ∃ start, certified refs t u r start := by
  have one (q : Paragraph) : ∃ f, issued refs t u r q f := by
    let i := (Ix) q
    obtain ⟨x,w⟩ := (localAt refs F i).registered.realizable (entry (number refs i)).proved
      (inputs refs F S i) (valid (q,()) (active q)).1
    exact ⟨_,x,w,rfl⟩
  exact ⟨fun q => (one q).choose,fun q _ => (one q).choose_spec⟩

end Obligations.Audit.BookEnumerate
