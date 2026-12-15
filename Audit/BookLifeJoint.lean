import Audit.BookLifeFile
namespace Obligations.Audit.BookLife
open BookFill.ChargeTests BookChronology BookDiagnosis.Positive
open SuretyConsistency (FilingBounds)
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

abbrev Ask := History × Nat
abbrev Pick := FilingBounds → Nat

def key (ys : History) := (docket issued endDate 8 500 ys).history

def reports (f : Facts) (q : Ask) (gross : Nat) : Prop :=
  cap (result f q.1) = some q.2 ∧ q.2 ≤ gross

def emit (f : Facts) (q : Ask) (gross : Nat) : Bool :=
  (cap (result f q.1) == some q.2) && decide (q.2 ≤ gross)

theorem emit_iff (f : Facts) (q : Ask) (n : Nat) :
    emit f q n = true ↔ reports f q n := by
  simp [emit,reports]

def least : List Ask → Pick
  | [], d => min d.collectible d.lower
  | q::qs, d => if key q.1 = d then max q.2 (least qs d) else least qs d

theorem floor (qs : List Ask) (d : FilingBounds) :
    min d.collectible d.lower ≤ least qs d := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih => rw [least]; split <;> omega

theorem covers (qs : List Ask) (q : Ask) (h : q ∈ qs) :
    q.2 ≤ least qs (key q.1) := by
  induction qs with
  | nil => cases h
  | cons a qs ih =>
    rw [least]
    rcases List.mem_cons.mp h with rfl|h
    · rw [if_pos rfl]; exact Nat.le_max_left ..
    have := ih h
    split <;> omega

theorem smallest (qs : List Ask) (pick : Pick) (d : FilingBounds)
    (base : min d.collectible d.lower ≤ pick d)
    (ok : ∀ q ∈ qs, q.2 ≤ pick (key q.1)) : least qs d ≤ pick d := by
  induction qs with
  | nil => exact base
  | cons a qs ih =>
    rw [least]
    have tail := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    split
    · next eq =>
      have head := ok a (List.mem_cons_self ..)
      rw [eq] at head
      omega
    exact tail

def rows (qs : List Ask) (pick : Pick) :=
  qs.map fun q => (q.1,pick (key q.1))

theorem compatible_iff (qs : List Ask) (pick : Pick) :
    compatible (rows qs pick) = true ↔
    ∀ q ∈ qs, BookEffective.legal (key q.1) (pick (key q.1)) := by
  let row := fun q : Ask => (q.1,pick (key q.1))
  let col := fun q : Ask => (key q.1,q.2)
  change BookEffective.check ((qs.map row).map col) = true ↔ _
  constructor
  · intro h q hq
    exact ((BookEffective.check_iff _).mp h _ (List.mem_map_of_mem col (List.mem_map_of_mem row hq))).1
  intro h
  apply BookEffective.feasible _ pick
  intro u hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  exact ⟨h q hq,rfl⟩

variable (part objected intact yes : Bool) (seq : Sequence)
variable (m : Variant) (x : Option Nat) (gap : Option Int) (f : Facts) (qs : List Ask)

def joint :=
  ∃ pick : Pick, together (termsOf m) part objected intact yes seq x gap (rows qs pick) ∧
    ∀ q ∈ qs, reports f q (pick (key q.1))

def check :=
  batch m x gap (rows qs (least qs)) &&
    qs.all (fun q => emit f q (least qs (key q.1)))

theorem exact105 : check m x gap f qs = true ↔ joint part objected intact yes seq m x gap f qs := by
  rw [check,Bool.and_eq_true,batch_iff part objected intact yes seq,List.all_eq_true]
  constructor
  · exact fun h => ⟨least qs,h.1,fun q hq => (emit_iff ..).mp (h.2 q hq)⟩
  rintro ⟨pick,sol,h⟩
  rw [together_iff,compatible_iff] at sol ⊢
  have bound (q : Ask) (hq : q ∈ qs) : q.2 ≤ pick (key q.1) := (h q hq).2
  have le (q : Ask) (hq : q ∈ qs) : least qs (key q.1) ≤ pick (key q.1) :=
    smallest qs pick _ (sol.2 q hq).1 bound
  refine ⟨⟨sol.1,fun q hq => ⟨floor qs _,Nat.le_trans (le q hq) (sol.2 q hq).2⟩⟩,?_⟩
  intro q hq
  exact (emit_iff ..).mpr ⟨(h q hq).1,covers qs q hq⟩

end Obligations.Audit.BookLife
