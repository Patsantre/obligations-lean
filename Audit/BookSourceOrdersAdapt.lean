import Audit.BookSourceOrdersBranches
namespace Obligations.Audit.BookSourceOrders
open BookPriority
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
open BookRanks ProperPerformanceConsistency Consistency Composition

variable {Y : Type} (xs : Requests Y) (ys : Resolved Y)

theorem hasCase (q : Question) : ∃ z, z ∈ casesOf q :=
  ⟨_,covers _ _ _ (completed q.data .absent (by decide))⟩

theorem hasBranch : ∃ us, faithful xs us := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons a xs ih =>
    obtain ⟨us,h⟩ := ih
    exact ⟨_,.cons ⟨_,completed a.2.data .absent (by decide),rfl⟩ h⟩

theorem locate (h : faithful xs ys) (u : Y × Question) (m : u ∈ xs) :
    ∃ z ∈ casesOf u.2, (u.1,u.2,z) ∈ ys := by
  induction h with
  | nil => cases m
  | @cons y q z xs ys b _ ih =>
    rcases List.mem_cons.mp m with rfl|g
    · obtain ⟨f,c,rfl⟩ := b
      exact ⟨_,covers _ _ _ c,.head _⟩
    obtain ⟨v,a,k⟩ := ih g
    exact ⟨v,a,.tail _ k⟩

theorem liftCase (u : Y × Question) (m : u ∈ xs) (z : Result) (k : z ∈ casesOf u.2) :
    ∃ us, faithful xs us ∧ (u.1,u.2,z) ∈ us := by
  induction xs with
  | nil => cases m
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl|g
    · obtain ⟨us,h⟩ := hasBranch xs
      obtain ⟨f,c,e⟩ := (exactList _ _ (routes _) _).mp k
      exact ⟨_,.cons ⟨f,c,e.symm⟩ h,.head _⟩
    obtain ⟨us,h,i⟩ := ih g
    exact ⟨_,.cons ⟨_,completed a.2.data .absent (by decide),rfl⟩ h,.tail _ i⟩

def fixed (read : Y → Option Nat) :=
  ∀ u ∈ xs, confirms u.2 (read u.1)

theorem restrict (read : Y → Option Nat) (a : fixed xs read) (b : faithful xs ys) :
    respects ys read := by
  induction b with
  | nil => simp [respects]
  | @cons y q z xs ys h _ ih =>
    intro u m
    rcases List.mem_cons.mp m with rfl|g
    · obtain ⟨f,c,rfl⟩ := h
      exact (determination q _).mp (a _ (.head _)) f c
    exact ih (fun i j => a i (.tail _ j)) _ g

variable (sheet : (Y → Option Nat) → Prop)

def adaptive := ∀ us, faithful xs us → ∃ read, sheet read ∧ respects us read

theorem stableAmounts :
    (∃ read, sheet read ∧ fixed xs read) ↔
      adaptive xs sheet ∧ xs.all (fun u => consistentAmount u.2) = true := by
  simp only [List.all_eq_true,consistentAmount,beq_iff_eq]
  constructor
  · rintro ⟨read,hit,h⟩
    refine ⟨fun us c => ⟨read,hit,restrict xs us read h c⟩,?_⟩
    intro u m x a y b
    have eq := ((confirmation ..).mp (h u m)).2
    exact Option.some.inj ((eq x a).symm.trans (eq y b))
  rintro ⟨each,same⟩
  obtain ⟨us,h⟩ := hasBranch xs
  obtain ⟨read,hit,g⟩ := each us h
  refine ⟨read,hit,?_⟩
  intro u m
  apply (confirmation ..).mpr
  constructor
  · apply (allCovered _).mpr
    intro z k
    obtain ⟨vs,j,i⟩ := liftCase xs u m z k
    obtain ⟨r,_,b⟩ := each vs j
    exact ((proper ..).mp (b _ i).choose_spec.2).1
  intro n a
  obtain ⟨z,k,i⟩ := locate xs us h u m
  obtain ⟨t,e,w⟩ := g _ i
  obtain ⟨p,r⟩ := (proper ..).mp w
  have found : ∃ v, v ∈ values u.2 z := by
    cases eq : values u.2 z with
    | nil => exact (p eq).elim
    | cons v _ => exact ⟨v,by simp⟩
  obtain ⟨v,hv⟩ := found
  exact e.trans (congrArg some ((r v hv).trans (same u m v ((bindMem ..).mpr ⟨z,k,hv⟩) n a)))

end Obligations.Audit.BookSourceOrders
