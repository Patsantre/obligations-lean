import Audit.PublicActRegister
import Audit.PortionPartitionConsistency

namespace Obligations.Audit.PublicActPortions
open Subsidiary (Portion)
open PublicAct

structure OpenParts where
  legal : List Portion
  performance : List Portion

def fromBooks [DecidableEq P] (r : Result P) (key : Key P) (part : Portion) :
    Except (Damages.Issue String) OpenParts := do
  let l ← r.legal.history key r.cut r.asOf
  let p ← r.performance.history key r.cut r.asOf
  return ⟨← l.openParts part r.cut r.asOf,← p.openParts part r.cut r.asOf⟩

def fields (s : OpenParts) (unit : Nat) :=
  (s.legal.any (·.has unit),s.performance.any (·.has unit))

structure Difference where
  part : Portion
  first : Bool × Bool
  second : Bool × Bool
  deriving DecidableEq

private def boundaries (l r : OpenParts) := l.legal ++ l.performance ++ r.legal ++ r.performance

def differences (area : Portion) (l r : OpenParts) : List Difference :=
  ((area.pieces (boundaries l r) (fun _ => true)).filter (fun q => fields l q.lo != fields r q.lo)).map
    (fun q => ⟨q,fields l q.lo,fields r q.lo⟩)

private theorem constant_on_piece (area q : Portion) (cuts xs : List Portion)
    (piece : q ∈ area.pieces cuts (fun _ => true)) (included : ∀ x ∈ xs, x ∈ cuts)
    (unit : Nat) (inside : q.has unit = true) : xs.any (·.has q.lo) = xs.any (·.has unit) := by
  have start : q.has q.lo = true := by simp [Portion.has] at inside ⊢; omega
  have spread (x : Portion) (mem : x ∈ xs) (i j : Nat) (hi : q.has i = true)
      (hj : q.has j = true) (yes : x.has i = true) : x.has j = true := by
    have bounds := PortionPartitionConsistency.piece_inside_cut area q x cuts _ piece (included x mem) i ⟨hi,yes⟩
    simp [Portion.has] at hj ⊢
    omega
  cases a : xs.any (·.has q.lo) <;> cases b : xs.any (·.has unit) <;> try rfl
  · obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp b
    have bad : xs.any (·.has q.lo) = true := List.any_eq_true.mpr ⟨x,mem,spread x mem _ _ inside start hit⟩
    rw [a] at bad
    contradiction
  · obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp a
    have bad : xs.any (·.has unit) = true := List.any_eq_true.mpr ⟨x,mem,spread x mem _ _ start inside hit⟩
    rw [b] at bad
    contradiction

private theorem piece_fields (area q : Portion) (l r : OpenParts)
    (piece : q ∈ area.pieces (boundaries l r) (fun _ => true)) (hit : q.has u = true) :
    fields l q.lo = fields l u ∧ fields r q.lo = fields r u := by
  constructor <;> apply Prod.ext <;>
    apply constant_on_piece area q _ _ piece _ _ hit <;>
    simp [boundaries,ChoiceLossBook.mem_append] <;> intro x mem <;> simp [mem]

theorem differences_exact (area : Portion) (l r : OpenParts) (unit : Nat)
    (inside : area.lo ≤ unit ∧ unit < area.hi) (before after : Bool × Bool) :
    (∃ d ∈ differences area l r, d.part.has unit = true ∧ d.first = before ∧ d.second = after) ↔
      fields l unit = before ∧ fields r unit = after ∧ before ≠ after := by
  constructor
  · rintro ⟨d,mem,hit,left,right⟩
    obtain ⟨q,accepted,rfl⟩ := List.mem_map.mp mem
    obtain ⟨piece,diff⟩ := List.mem_filter.mp accepted
    obtain ⟨one,two⟩ := piece_fields area q l r piece hit
    exact ⟨one.symm.trans left,two.symm.trans right,by simpa [← left,← right] using diff⟩
  · rintro ⟨rfl,rfl,diff⟩
    let ps := area.pieces (boundaries l r) (fun _ => true)
    have count := PortionPartitionConsistency.full_partition area (boundaries l r) unit inside
    cases eq : ps.filter (·.has unit) with
    | nil => change (ps.filter _).length = 1 at count; rw [eq] at count; contradiction
    | cons q qs =>
      have mem : q ∈ ps.filter (·.has unit) := eq ▸ List.Mem.head _
      obtain ⟨piece,hit⟩ := List.mem_filter.mp mem
      obtain ⟨one,two⟩ := piece_fields area q l r piece hit
      refine ⟨_,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨piece,?_⟩,rfl⟩,hit,one,two⟩
      simpa [one,two] using diff

theorem differences_empty (area : Portion) (l r : OpenParts) :
    differences area l r = [] ↔ ∀ u, area.lo ≤ u → u < area.hi → fields l u = fields r u := by
  constructor
  · intro empty u lo hi
    apply Classical.byContradiction
    intro diff
    obtain ⟨d,mem,_⟩ := (differences_exact area l r u ⟨lo,hi⟩ _ _).mpr ⟨rfl,rfl,diff⟩
    rw [empty] at mem
    contradiction
  · intro same
    cases eq : differences area l r with
    | nil => rfl
    | cons d rest =>
      have mem : d ∈ differences area l r := eq ▸ List.Mem.head _
      obtain ⟨q,accepted,_⟩ := List.mem_map.mp mem
      obtain ⟨piece,diff⟩ := List.mem_filter.mp accepted
      have bounds := PortionPartitionConsistency.piece_start _ _ _ _ piece
      simp [same q.lo bounds.1 bounds.2] at diff

/-- Две версии актов сравниваются по одной исходной книге на общие даты. -/
def compare [DecidableEq P] (base : Discharge.Book String P) (left right : List (Ban P))
    (key : Key P) (extent : Discharge.Extent) (cut seen : Surety.Moment) := do
  let duty ← base.findDuty key
  let area ← duty.range extent
  let first ← project base left cut seen
  let second ← project base right cut seen
  let l ← fromBooks first key area
  let r ← fromBooks second key area
  return (PublicActRegister.differences first second,differences area l r)

theorem compare_empty [DecidableEq P] (base : Discharge.Book String P) (left right : List (Ban P))
    (key : Key P) (extent : Discharge.Extent) (cut seen : Surety.Moment)
    (duty : base.findDuty key = .ok d) (range : d.range extent = .ok area)
    (one : project base left cut seen = .ok first) (two : project base right cut seen = .ok second)
    (readL : fromBooks first key area = .ok l) (readR : fromBooks second key area = .ok r) :
    compare base left right key extent cut seen = .ok ([],[]) ↔
      (∀ id, first.assessments.lookup id = second.assessments.lookup id) ∧
      ∀ u, area.lo ≤ u → u < area.hi → fields l u = fields r u := by
  simp [compare,duty,range,one,two,readL,readR,bind,Except.bind,pure,Except.pure,
    differences_empty,PublicActRegister.differences_empty]

end Obligations.Audit.PublicActPortions
