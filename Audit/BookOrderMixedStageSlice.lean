import Audit.BookOrderMixedStageInquiry
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy

def slice (ids : List I) (js : List J) (r : Relation) :=
  chronological r ∧ (∀ i ∈ ids, accepts (observations ds K i) (restrict r)) ∧
  (∀ j ∈ js, (rules j).run r = true) ∧
  ∀ i ∈ ids, ∀ l ∈ ids, (!edge i l || Fixed.pass (some (T i)) (some (T l))) = true

local notation "S" => slice ds policy vs edge rules

theorem shrink {ids is' : List I} {js js' : List J} {r : Relation}
    (hi : ∀ i ∈ ids, i ∈ is') (hj : ∀ j ∈ js, j ∈ js') (m : S is' js' r) : S ids js r :=
  ⟨m.1,fun i k => m.2.1 i (hi i k),fun j k => m.2.2.1 j (hj j k),
    fun i k l n => m.2.2.2 i (hi i k) l (hi l n)⟩

theorem eachSlice {r : Relation} (m : F r) (ids : List I) (js : List J) : S ids js r := by
  obtain ⟨ok,c,all,w⟩ := m
  rw [Fixed.shared105,computed] at w
  refine ⟨c,fun i _ => ok i,fun j _ => all j,?_⟩
  intro i _ l _
  simp only [Bool.or_eq_true,Fixed.pass,Fixed.agrees_exact]
  cases e : edge i l with
  | false => exact .inl rfl
  | true => exact .inr (w i l e)

def plusTest (test : Constraint) : Option J → Constraint
  | none => test
  | some j => rules j

theorem memberJoin {A : Type} (x : A) (l k : List A) : x ∈ l ++ k ↔ x ∈ l ∨ x ∈ k := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih,or_assoc]

theorem slice_exact (h : filed ds policy vs) (ids : List I) (js : List J) (test : Constraint) :
    audit a.journal rows vs edge (plusTest rules test) ids (none :: js.map some) = some true ↔
      ∃ r, S ids js r ∧ test.run r = true := by
  rw [read_rules _ _ _ _ _ h,solve_exact]
  constructor
  · rintro ⟨same,r,c,all⟩
    exact ⟨r,⟨c,fun i k => (posting_exact ..).mp (all _ (List.mem_append_of_mem_left _
      (List.mem_map_of_mem Sum.inl k))),fun j k => all (.inr (some j))
        (List.mem_append_of_mem_right _ (List.mem_map_of_mem Sum.inr
          (.tail _ (List.mem_map_of_mem some k)))),same⟩,
      all (.inr none) (List.mem_append_of_mem_right _ (List.mem_map_of_mem Sum.inr (.head _)))⟩
  rintro ⟨r,⟨c,ok,all,same⟩,yes⟩
  refine ⟨same,r,c,?_⟩
  rintro (i|(_|j)) m
  · exact (posting_exact ..).mpr (ok i (by simpa [memberJoin,List.mem_map,Function.comp_def] using m))
  · exact yes
  exact all j (by simpa [memberJoin,List.mem_map,Function.comp_def] using m)


theorem sliceCompact (h : filed ds policy vs) (test : Constraint) :
    (∃ r, F r ∧ test.run r = true) ↔ ∀ ids js, ∃ r, S ids js r ∧ test.run r = true := by
  constructor
  · rintro ⟨r,m,pass⟩ ids js
    exact ⟨r,eachSlice _ _ _ _ _ m ids js,pass⟩
  intro small
  have full : joint105 ds policy vs edge (plusTest rules test) := by
    apply (entire105 _ _ _ _ _ h).mpr
    intro ids ks
    obtain ⟨r,⟨c,ok,all,same⟩,yes⟩ := small ids (ks.filterMap id)
    rw [read_rules _ _ _ _ _ h,solve_exact]
    refine ⟨same,r,c,?_⟩
    rintro (i|(_|j)) m
    · exact (posting_exact ..).mpr (ok i (by simpa [memberJoin,List.mem_map] using m))
    · exact yes
    have mem : some j ∈ ks := by simpa [memberJoin,List.mem_map] using m
    apply all j
    clear m all
    induction ks with
    | nil => contradiction
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with rfl|k
      · simp [List.filterMap]
      cases x <;> simp [List.filterMap,ih k]
  obtain ⟨r,ok,c,all,w⟩ := full
  exact ⟨r,⟨ok,c,fun j => all (some j),w⟩,all none⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
