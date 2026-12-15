import Audit.BookJointAmountsCheck
namespace Obligations.Audit.BookJointFields
open ParagraphFields
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {Q Y W J : Type} (legal : W → Prop) (view : W → Q → Y)

def agrees (xs : List Q) (f g : Q → Y) := ∀ i ∈ xs, f i = g i

variable [DecidableEq Q]
def pin (xs : List Q) (f : Q → Y) : Report Q (fun _ => Y) :=
  fun i => if i ∈ xs then some (f i) else none

theorem pin_exact (xs : List Q) (f g : Q → Y) :
    extendsReport g (pin xs f) ↔ agrees xs g f := by
  constructor
  · intro h q m
    exact h q _ (by simp [pin,m])
  intro h q u e
  by_cases m : q ∈ xs
  · simp [pin,m] at e
    exact (h q m).trans e
  simp [pin,m] at e

theorem patterns (options : Q → List Y) (base : Q → Y) (xs : List Q) :
    ∃ fs : List (Q → Y), ∀ g : Q → Y, (∀ q, g q ∈ options q) →
      ∃ f ∈ fs, agrees xs g f := by
  induction xs with
  | nil => exact ⟨[base],fun _ _ => ⟨base,.head _,by simp [agrees]⟩⟩
  | cons q qs ih =>
    obtain ⟨fs,h⟩ := ih
    refine ⟨(options q).bind (fun v => fs.map fun f i => if i = q then v else f i),?_⟩
    intro g ok
    obtain ⟨f,m,a⟩ := h g ok
    refine ⟨_,BookJointChoice.bind_mem.mpr ⟨_,ok q,List.mem_map.mpr ⟨f,m,rfl⟩⟩,?_⟩
    intro i mem
    by_cases id : i = q
    · simp [id]
    simp [id] at mem ⊢
    exact a i mem

variable (request : J → W → Prop)

def nearby (xs : List Q) (j : J) (g : Q → Y) :=
  ∃ w, legal w ∧ request j w ∧ agrees xs g (view w)

noncomputable def boundedTest (base : Q → Y) (options : Q → List Y)
    (bound : ∀ w, legal w → ∀ q, view w q ∈ options q) (xs : List Q) (j : J) :
    FiniteCharacter.Tests (V := fun _ => Y) (nearby legal view request xs j) := by
  letI : DecidableEq Q := Classical.typeDecidableEq _
  have pat := patterns options base xs
  let good := nearby legal view request xs j
  let accepted := pat.choose.filter (fun f => @decide (good f) (Classical.propDecidable _))
  apply FiniteCharacter.single _ (accepted.map (pin xs))
  intro g
  constructor
  · rintro ⟨w,ok,pass,h⟩
    obtain ⟨f,m,eq⟩ := pat.choose_spec (view w) (bound w ok)
    have yes : good f := ⟨w,ok,pass,fun i u => (eq i u).symm⟩
    have mem : f ∈ accepted := List.mem_filter.mpr ⟨m,@decide_eq_true _ (Classical.propDecidable _) yes⟩
    exact ⟨_,List.mem_map.mpr ⟨f,mem,rfl⟩,(pin_exact ..).mpr
      (fun i u => (h i u).trans (eq i u))⟩
  rintro ⟨r,m,h⟩
  obtain ⟨f,k,rfl⟩ := List.mem_map.mp m
  have yes : good f := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp k).2
  obtain ⟨w,ok,pass,eq⟩ := yes
  exact ⟨w,ok,pass,fun i u => ((pin_exact ..).mp h i u).trans (eq i u)⟩

theorem limitExists (options : Q → List Y) (bound : ∀ w, legal w → ∀ q, view w q ∈ options q)
    (ok : ∀ js : List J, ∃ w, legal w ∧ ∀ j ∈ js, request j w) :
    ∃ g, ∀ xs j, nearby legal view request xs j g := by
  obtain ⟨w,_,_⟩ := ok []
  let pred := fun u : List Q × J => nearby legal view request u.1 u.2
  have fin : FiniteCharacter.finiteCases pred := by
    intro us
    obtain ⟨a,h,pass⟩ := ok (us.map Prod.snd)
    exact ⟨view a,fun u m => ⟨a,h,pass _ (List.mem_map.mpr ⟨u,m,rfl⟩),fun _ _ => rfl⟩⟩
  obtain ⟨g,h⟩ := (FiniteCharacter.compact pred
    (fun u => boundedTest legal view request (view w) options bound u.1 u.2)).mpr fin
  exact ⟨g,fun xs j => h (xs,j)⟩

end Obligations.Audit.BookJointFields
