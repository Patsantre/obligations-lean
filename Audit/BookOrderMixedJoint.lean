import Audit.BookOrderMixedEvents
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "K" => keyOf vs (reference ∘ vs)

def joint105 :=
  ∃ (r : Relation) (ok : explains ds K (restrict r)), chronological r ∧
    (∀ j, (rules j).run r = true) ∧
    JointlyRealizable (Fixed.shared (chosen ds K (restrict r) ok) policy (fun i l => edge i l = true))

theorem joint_iff :
    joint105 ds policy vs edge rules ↔
      (∃ r, chronological r ∧ ∀ x, (combine (observations ds K) rules x).run r = true) ∧
      Fixed.consistent (fun i l => edge i l = true) (proposed ds policy) := by
  constructor
  · rintro ⟨r,ok,c,passes,h⟩
    rw [Fixed.shared105,computed] at h
    refine ⟨⟨r,c,?_⟩,h⟩
    rintro (i|j)
    · exact (posting_exact ..).mpr (ok i)
    exact passes j
  rintro ⟨⟨r,c,h⟩,same⟩
  have ok : explains ds K (restrict r) := fun i => (posting_exact ..).mp (h (.inl i))
  refine ⟨r,ok,c,fun j => h (.inr j),?_⟩
  rw [Fixed.shared105,computed]
  exact same

def audit (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) : Option Bool :=
  if ready db log vs ids then
    some (mutually db log vs ids edge &&
      solve (combine (observedAt db log vs (reference ∘ vs)) rules)
        (ids.map Sum.inl ++ js.map Sum.inr))
  else none

theorem read_rules (h : filed ds policy vs) (ids : List I) (js : List J) :
    audit a.journal rows vs edge rules ids js = some true ↔
    (∀ i ∈ ids, ∀ l ∈ ids, (!edge i l ||
      Fixed.pass (some (proposed ds policy i)) (some (proposed ds policy l))) = true) ∧
    solve (combine (observations ds K) rules) (ids.map Sum.inl ++ js.map Sum.inr) = true := by
  have available : ready a.journal rows vs ids = true := by
    simp [ready,read_filed ds policy vs h]
  have eq : observedAt a.journal rows vs (reference ∘ vs) = observations ds K := by
    funext i
    simp only [observedAt,details,readAt,read_filed ds policy vs h,observed,Option.getD,
      observations,observe,(h i).2.2.2.2.2.1]
  simp only [audit,available,if_true,eq,Option.some.injEq,Bool.and_eq_true,mutually,
    List.all_eq_true,entry_eq ds policy vs h]

private theorem keep {X Y : Type} (f : X → Option Y) (xs : List X) {x : X} {y : Y}
    (m : x ∈ xs) (eq : f x = some y) : y ∈ xs.filterMap f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · simp [List.filterMap,eq]
    cases e : f a <;> simp [List.filterMap,e,ih h]

theorem combined_iff (cs : I ⊕ J → Constraint) :
    (∃ r, chronological r ∧ ∀ x, (cs x).run r = true) ↔
      ∀ ids : List I, ∀ js : List J, solve cs (ids.map Sum.inl ++ js.map Sum.inr) = true := by
  rw [compact]
  constructor
  · exact fun h _ _ => h _
  intro h xs
  let left := xs.filterMap (fun x => match x with | .inl i => some i | .inr _ => none)
  let right := xs.filterMap (fun x => match x with | .inl _ => none | .inr j => some j)
  obtain ⟨r,c,ok⟩ := (solve_exact ..).mp (h left right)
  refine (solve_exact ..).mpr ⟨r,c,?_⟩
  rintro (i|j) m
  · exact ok _ (List.mem_append_of_mem_left _ (List.mem_map_of_mem Sum.inl
      (keep _ _ m rfl : i ∈ left)))
  exact ok _ (List.mem_append_of_mem_right _ (List.mem_map_of_mem Sum.inr
    (keep _ _ m rfl : j ∈ right)))

theorem entire105 (h : filed ds policy vs) :
    joint105 ds policy vs edge rules ↔
      ∀ ids js, audit a.journal rows vs edge rules ids js = some true := by
  rw [joint_iff,combined_iff]
  simp only [read_rules ds policy vs edge rules h,Bool.or_eq_true,Fixed.pass,Fixed.agrees_exact]
  constructor
  · rintro ⟨all,same⟩ ids js
    refine ⟨?_,all ids js⟩
    intro i _ l _
    cases e : edge i l with
    | false => exact .inl rfl
    | true => exact .inr (same i l e)
  intro all
  refine ⟨fun ids js => (all ids js).2,?_⟩
  intro i l e
  exact ((all [i,l] []).1 i (by simp) l (by simp)).resolve_left (by simp [e])

theorem finite105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    audit a.journal rows vs edge rules ids js = some true ↔ joint105 ds policy vs edge rules := by
  rw [entire105 _ _ _ _ _ h]
  constructor
  · simp only [read_rules ds policy vs edge rules h,solve_exact]
    rintro ⟨same,r,c,all⟩ xs ys
    refine ⟨fun i _ l _ => same i (ci i) l (ci l),r,c,?_⟩
    rintro (i|j) _
    · exact all _ (List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (ci i)))
    exact all _ (List.mem_append_of_mem_right _ (List.mem_map_of_mem _ (cj j)))
  exact fun all => all ids js

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
