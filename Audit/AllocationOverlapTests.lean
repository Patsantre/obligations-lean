import Audit.AllocationCrossChecks
import Audit.AllocationGroupTests

/- Контрольные суммы одной ведомости. Связи между полями заданы для
проверки реконструкции и не являются правилами распределения выплат. -/
namespace Obligations.Audit.AllocationOverlapTests
open AllocationGroupTests AllocationOverlap AllocationCrossChecks AllocationGroups
open ReturnCapacity (sum)
def left (l : Nat) : Group Field := ([.bank,.penalty],l)
def middle (m : Nat) : Group Field := ([.principal,.penalty],m)
def right (r : Nat) : Group Field := ([.surety,.penalty],r)
def ledger := groups 7 14

def result (cs : List (Group Field)) :=
  AllocationCrossChecks.search ledger cs (rows 7) rules base

def Accepted (cs : List (Group Field)) := Realized ledger cs base a (uses 7)

theorem certified (cs : List (Group Field)) : Correct (Accepted cs) (result cs) := by
  apply AllocationCrossChecks.exact_search
  · simp [ledger,fields,groups,damages,rest,ReturnCapacity.distinct]
  · intro i _
    cases i <;> simp [ledger,fields,groups,damages,rest]
  · intro j _
    cases j <;> simp [rules]
  · exact fun j _ => represents 7 14 j

theorem feasible (cs : List (Group Field)) :
    (∃ x, Accepted cs x) ↔ (result cs).isSome = true :=
  exists_iff _ _ (certified cs)

theorem pairwise :
    (∃ x, Accepted [left 5,middle 6] x) ∧
    (∃ x, Accepted [left 5,right 3] x) ∧
    (∃ x, Accepted [middle 6,right 3] x) ∧
    ¬ (∃ x, Accepted [left 5,middle 6,right 3] x) := by
  simp only [feasible]
  exact ⟨rfl,rfl,rfl,by decide⟩

theorem determined (r : Nat) (x : Field → Nat) (h : Accepted [left 5,middle 6,right r] x) :
    r = 5 ∧ report x = (2,3,2,3,6,5) := by
  obtain ⟨fit,_,each⟩ := (AllocationUses.lift ..).mpr h.1.2
  have one (j : Rule) := (represents 7 14 j x fit h.1.1).mp (each j)
  have f := one .split
  have d := one .demandBound
  have b := one .charge
  change ∃ t ∈ [AllocationSecurity.point base .balance 5,AllocationSecurity.point base .balance 10],
    AllocationSearch.Fits _ t x at b
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at f d
  have hp : 0 ≤ x .principal ∧ x .principal ≤ 3 :=
    f .principal (by simp [groups,fields,damages,rest])
  have hs : 0 ≤ x .surety ∧ x .surety ≤ 2 :=
    f .surety (by simp [groups,fields,damages,rest])
  have hd : 3 ≤ x .filing ∧ x .filing ≤ 6 :=
    d .filing (by simp [groups,fields,damages,rest])
  have u := h.1.1 (damages 7) (.head _)
  have v := h.1.1 (rest 14) (.tail _ (.head _))
  have l := h.2 (left 5) (.head _)
  have m := h.2 (middle 6) (.tail _ (.head _))
  have z := h.2 (right r) (.tail _ (.tail _ (.head _)))
  simp only [damages,rest,left,middle,right,sum] at u v l m z
  obtain ⟨t,mem,w⟩ := b
  have hb := w .balance (by simp [groups,fields,damages,rest])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  simp only [report,Prod.mk.injEq]
  rcases mem with rfl | rfl <;> simp [AllocationSecurity.point,AllocationSecurity.band] at hb <;> omega

theorem recover (r : Nat) : (∃ x, Accepted [left 5,middle 6,right r] x) ↔ r = 5 := by
  constructor
  · rintro ⟨x,h⟩
    exact (determined r x h).1
  · rintro rfl
    exact (feasible _).mpr rfl

end Obligations.Audit.AllocationOverlapTests
