import Audit.BookDiagnosis
namespace Obligations.Audit.BookDiagnosis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open BookCoherence (World answers)
open ParagraphReview (paragraphs covers)
open BookJointChoice (mem_cat)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (scope : Assessment H Unit → Prop)
local notation "A" => Assessment H Unit
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I

def subsets : Group → List Group
  | [] => [[]]
  | a::xs => subsets xs ++ (subsets xs).map (List.cons a)

theorem count (xs : Group) : (subsets xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem included (xs : Group) (b : Paragraph → Bool) : xs.filter b ∈ subsets xs := by
  induction xs with
  | nil => exact List.Mem.head _
  | cons a xs ih =>
    rw [subsets,mem_cat,List.filter]
    split
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact .inl ih

def Sub (g h : Group) := ∀ a ∈ g, a ∈ h

theorem representative (g : Group) :
    ∃ h ∈ subsets paragraphs, Sub g h ∧ Sub h g := by
  letI := Classical.propDecidable
  refine ⟨_,included paragraphs (fun a => decide (a ∈ g)),?_,?_⟩
  · exact fun a m => List.mem_filter.mpr ⟨covers _,decide_eq_true m⟩
  · exact fun a m => of_decide_eq_true (List.mem_filter.mp m).2

local notation "Pass" => trial refs p tag scope
local notation "Full" => possible refs p tag scope

theorem weaken (r : Profile) {g h : Group} (sub : Sub g h) :
    Full r h → Full r g := by
  rintro ⟨w,f⟩
  exact ⟨w,fun q m => f q (sub _ m)⟩

theorem sampleFor (r : Profile) (g : Group) :
    ∃ xs : List (Req), ∀ ys : List (Req), (∀ q ∈ xs, q ∈ ys) → Pass ys r g → Full r g := by
  by_cases ok : Full r g
  · exact ⟨[],fun _ _ _ => ok⟩
  apply Classical.byContradiction
  intro no
  apply ok
  apply (compact ..).mpr
  intro xs
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨xs,?_⟩
  rintro ys sub ⟨w,f⟩
  exact False.elim (bad ⟨w,fun q m => f q (sub q m)⟩)

def casesToCheck := profiles.bind (fun r => (subsets paragraphs).map (fun g => (r,g)))

theorem together (cases : List (Profile × Group)) :
    ∃ xs : List (Req), ∀ ys : List (Req), (∀ q ∈ xs, q ∈ ys) →
      ∀ c ∈ cases, Pass ys c.1 c.2 → Full c.1 c.2 := by
  induction cases with
  | nil => exact ⟨[],fun _ _ _ m => by cases m⟩
  | cons c cs ih =>
    obtain ⟨xs,f⟩ := sampleFor refs p tag scope c.1 c.2
    obtain ⟨zs,k⟩ := ih
    refine ⟨xs ++ zs,?_⟩
    intro ys inc d m
    rcases List.mem_cons.mp m with rfl|t
    · exact f ys (fun q h => inc q ((mem_cat ..).mpr (.inl h)))
    · exact k ys (fun q h => inc q ((mem_cat ..).mpr (.inr h))) d t

def faithful (xs : List (Req)) := ∀ r g, Pass xs r g ↔ Full r g

theorem simultaneous : ∃ xs, faithful refs p tag scope xs := by
  obtain ⟨xs,f⟩ := together refs p tag scope casesToCheck
  refine ⟨xs,?_⟩
  intro r g
  obtain ⟨h,mem,l,u⟩ := representative g
  have use := f xs (fun _ m => m) (r,h)
    ((Composition.member_bind ..).mpr ⟨r,exhaustive r,List.mem_map.mpr ⟨h,mem,rfl⟩⟩)
  constructor
  · rintro ⟨w,k⟩
    exact weaken refs p tag scope r l (use ⟨w,fun q m z => k q m (u _ z)⟩)
  · exact fun h => (compact ..).mp h xs

theorem sufficient (xs : List (Req)) (ok : faithful refs p tag scope xs)
    (ys : List (Req)) (larger : ∀ q ∈ xs, q ∈ ys) : faithful refs p tag scope ys := by
  intro r g
  constructor
  · rintro ⟨w,f⟩
    exact (ok r g).mp ⟨w,fun q m => f q (larger q m)⟩
  · exact fun h => (compact ..).mp h ys

theorem histories (inh : ∃ b, scope b) :
    ∃ bs : List (Subtype scope), ∀ r,
      BookGround.certified refs p tag r scope ↔
      ∃ w : W, ∀ b ∈ bs, ∀ i, condition refs p tag scope r (b,i) w := by
  obtain ⟨xs,h⟩ := simultaneous refs p tag scope
  refine ⟨xs.map Prod.fst,?_⟩
  intro r
  rw [← all105 refs p tag scope r inh]
  constructor
  · rintro ⟨w,k⟩
    exact ⟨w,fun b _ i => k (b,i) (covers _)⟩
  · rintro ⟨w,k⟩
    exact (h r paragraphs).mp ⟨w,fun q m _ => k q.1 (List.mem_map_of_mem _ m) q.2⟩
end Obligations.Audit.BookDiagnosis
