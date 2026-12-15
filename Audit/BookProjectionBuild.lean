import Audit.BookProjectionAll
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r
variable (rows : Paragraph → List (Report K V))

open BookEnumerate BookDerive
local notation "Ix" => fun q => index refs (q,())

def evidence := ∀ q : Paragraph, t.active (q,()) u = true →
  Needed (number refs ((Ix) q)) ((F).args ((Ix) q)) (inputs refs F S ((Ix) q))

noncomputable def classicalEvidence : evidence refs t u r := fun _ _ => classicalInput _ _ _

def compute (facts : evidence refs t u r) (q : Paragraph) : List (Report K V) :=
  let i := (Ix) q
  if on : t.active (q,()) u = true then
    let a := inputs refs F S i
    let p := number refs i
    let args := (F).args i
    if flexible p then (outcomes p args a).map ((F).write (q,()))
    else (runOne p args a (facts q on)).toList.map ((F).write (q,()))
  else []

theorem compute_exact (facts : evidence refs t u r) (valid : validAt refs T u r) :
    selected refs t u r (compute refs t u r facts) := by
  intro q on f
  let i := (Ix) q
  have v := valid (q,()) on
  simp only [compute,dif_pos on]
  cases h : flexible (number refs ((Ix) q)) with
  | true =>
    simp only [if_true,List.mem_map]
    exact exists_congr fun x => and_congr_left' (exact_outcomes (number refs i)
      ((F).args i) (inputs refs F S i) h v.1 x)
  | false =>
    have root : number refs i ∈ rootsNeeded :=
      List.mem_filter.mpr ⟨i.val.1.property,by simp [show flexible (number refs i) = false from h]⟩
    obtain ⟨y,e,w⟩ := BookDerive.sound (number refs i) ((F).args i)
      (inputs refs F S i) (facts q on) root v.1
    simp only [Bool.false_eq_true,if_false,e,Option.toList,List.map,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro rfl
      exact ⟨y,w,rfl⟩
    rintro ⟨x,wx,rfl⟩
    have fix : LocalVariants.fixed (number refs i) = true := by
      rw [BookEnumerate.classification] at h
      simpa only [Bool.not_eq_false'] using h
    exact v.2 x y wx w (LocalVariants.fixed_same _ fix _ _ _ _ v.1 wx w)

end Obligations.Audit.BookProjection
