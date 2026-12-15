import Audit.BookSetoffIntakeSource
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

variable {I K : Type} [DecidableEq K]
variable (zs : I → Desk.Form P B) (held : I → Bool) (key : I → K)
  (files : I → Evidence P T)

def faithful (index : K → Option (AssignedSetoff.Result P)) :=
  ∀ k v, index k = some v ↔ ∃ i, key i = k ∧ (zs i).fin.assignment = v

def coherent :=
  ∀ i j, key i = key j → (zs i).fin.assignment = (zs j).fin.assignment

theorem index_exact : (∃ index, faithful zs key index) ↔ coherent zs key := by
  constructor
  · rintro ⟨index,h⟩ i j same
    have a := (h (key j) _).mpr ⟨i,same,rfl⟩
    have b := (h (key j) _).mpr ⟨j,rfl,rfl⟩
    exact Option.some.inj (a.symm.trans b)
  intro agree
  obtain ⟨index,exactly⟩ := Desk.registry key (fun i => some (zs i).fin.assignment)
    (by intro i j eq u v a b
        exact (Option.some.inj a).symm.trans ((agree i j eq).trans (Option.some.inj b)))
  exact ⟨index,fun k v => by simpa using exactly k v⟩

theorem unique_index (a b : K → Option (AssignedSetoff.Result P))
    (left : faithful zs key a) (right : faithful zs key b) : a = b := by
  funext k
  have iff (v) := (left k v).trans (right k v).symm
  cases ha : a k with
  | some v => exact ((iff v).mp ha).symm
  | none =>
    cases hb : b k with
    | none => rfl
    | some v => rw [(iff v).mpr hb] at ha; contradiction

def solution :=
  Desk.solution zs held sarbash ∧ (∀ i, supported (zs i).fin (files i)) ∧
    ∃ index, faithful zs key index

def test (i j : I) :=
  Desk.test zs held sarbash i j &&
  decide (inspect (zs i).fin (files i) = none) &&
  decide (key i = key j → (zs i).fin.assignment = (zs j).fin.assignment)

theorem pairwise105 : solution zs held key files ↔ ∀ i j, test zs held key files i j = true := by
  simp only [solution,Desk.total,index_exact,coherent,test,Bool.and_eq_true,decide_eq_true_eq,supported_exact]
  exact ⟨fun h i j => ⟨⟨h.1 i j,h.2.1 i⟩,h.2.2 i j⟩,
    fun h => ⟨fun i j => (h i j).1.1,fun i => (h i i).1.2,fun i j => (h i j).2⟩⟩

def check (ids : List I) :=
  ids.all (fun i => decide (inspect (zs i).fin (files i) = none)) &&
  ids.all (fun i => ids.all (fun j =>
    decide (key i = key j → (zs i).fin.assignment = (zs j).fin.assignment))) &&
  Desk.check zs held sarbash ids

theorem check105 (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held key files ids = true ↔ solution zs held key files := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,supported_exact,
    Desk.primary105 zs held ids cover,solution,index_exact]
  exact ⟨fun h => ⟨h.2,fun i => h.1.1 i (cover i),fun i j => h.1.2 i (cover i) j (cover j)⟩,
    fun h => ⟨⟨fun i _ => h.2.1 i,fun i _ j _ => h.2.2 i j⟩,h.1⟩⟩
end Obligations.Audit.BookSetoffIntake
