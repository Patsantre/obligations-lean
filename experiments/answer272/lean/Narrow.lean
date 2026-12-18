import Distributions
import Grounds
import Deposit
import Performance
import SuccessionCases
import Reimbursement
import Intervals
import Closing

/-!
Дополнительные выводы по фактам. Не входят в решающую процедуру K.
Варианты исполняются на стороне доказательств после фиксации области. -/
namespace Ledger
namespace Narrow
open Allocation
set_option autoImplicit false
set_option maxHeartbeats 4000000

def byFacts : Gate → View
  | .stop _ u => u
  | .ready m q _ => common q (image m)

theorem agrees_with_facts (g : Gate) (s : Sheet) (h : accepts g s = true) :
    answer g s = some (byFacts g) := by
  cases g with
  | stop _ _ => contradiction
  | ready m q b =>
    change valid m s = true at h
    simp [answer,h,byFacts,same_reading h (realized m) q]

theorem uniform_read (m : Menu) (q : Ask) (b : Bool) (u : Data) :
    byFacts (.ready m q b) = .value u ↔ Consensus m q (.value u) :=
  uniform (realized m) _ _ (by simp)

theorem rejection_is_separate (g : Gate) (s : Sheet) :
    answer g s = none ↔ accepts g s = false := by
  cases g with
  | stop _ _ => simp [answer,accepts]
  | ready m q b => cases h : valid m s <;> simp [answer,accepts,h]

/-- P051. У первого долга обеспечение не установлено. У второго
его нет, и он созрел раньше. В этой модели других критериев нет. -/
theorem same_rank (t : Time) (paid : Nat) (secured : Bool) :
    byFacts (factsP051 t (bit secured) 0 paid askP051) = readOne (min 40 paid) := by
  have n : paid - (paid-40) = min 40 paid := by omega
  cases secured <;> change readOne (paid-(paid-40)) = _ <;> rw [n]

theorem opposing_rank (t : Time) (paid : Nat) (h : 0 < paid) (bound : paid < 100) :
    byFacts (factsP051 t 0 1 paid askP051) ≠
    byFacts (factsP051 t 1 1 paid askP051) := by
  change readOne (paid - min paid 60) ≠ readOne (paid - (paid-40))
  simp [readOne]
  omega

def u051 (t : Time) (second paid : Nat) : View :=
  let a := byFacts (factsP051 t 0 second paid askP051)
  let b := byFacts (factsP051 t 1 second paid askP051)
  if a = b then a else .divided

theorem recover051 (t : Time) (paid : Nat) :
    byFacts (factsP051 t 2 0 paid askP051) = .unknown ∧
    u051 t 0 paid = readOne (min 40 paid) := by
  refine ⟨rfl,?_⟩
  have ha := same_rank t paid false
  have hb := same_rank t paid true
  change byFacts (factsP051 t 0 0 paid askP051) = _ at ha
  change byFacts (factsP051 t 1 0 paid askP051) = _ at hb
  simp [u051,ha,hb]

theorem leave051 (t : Time) (paid : Nat) (positive : 0 < paid) (lt : paid < 100) :
    u051 t 1 paid = .divided := by
  simp [u051,opposing_rank t paid positive lt]

theorem concrete051 :
    byFacts (P051 [1,20,0,20,0,0,2,0,30]) = .unknown ∧
    u051 ⟨20,0,20,0,0⟩ 0 30 = readOne 30 ∧
    u051 ⟨20,0,20,0,0⟩ 0 70 = readOne 40 ∧
    u051 ⟨20,0,20,0,0⟩ 1 30 = .divided :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- P092. Отдельное чтение при праве суда сохранить начисленную сумму.
Сравнивается с обязательным выбором строго меньшей суммы в программе.
Не меняет P092. -/
def discretionary (cap : Nat) (keep : Bool) : Menu :=
  join (awardOptions cap keep) (rule [unit,mark cap,zero])

theorem all_discretionary (cap : Nat) (keep : Bool) (h : 2 ≤ cap) (r : Row) :
    Licensed (discretionary cap keep) r ↔
    ∃ n, 0 < n ∧ n ≤ cap ∧ r = [1,n,0] := by
  unfold discretionary
  rw [join_iff,reductions _ _ h,singleton_iff]
  change (reduction r cap ∨ r = [1,cap,0]) ↔ _
  constructor
  · rintro (⟨n,p,l,e⟩|e)
    · exact ⟨n,p,by omega,e⟩
    · exact ⟨cap,by omega,Nat.le_refl _,e⟩
  · rintro ⟨n,p,l,e⟩
    by_cases a : n = cap
    · subst n; exact Or.inr e
    · exact Or.inl ⟨n,p,by omega,e⟩

theorem omission092 (cap : Nat) (keep : Bool) (h : 2 ≤ cap) (s : Sheet)
    (accepted : valid (awardOptions cap keep) s = true) :
    [1,cap,0] ∉ s ∧ valid (discretionary cap keep) s = false := by
  have missing : [1,cap,0] ∉ s := by
    intro a
    obtain ⟨n,_,lt,e⟩ := (reductions cap keep h _).mp (((criterion ..).mp accepted _) |>.mp a)
    simp at e
    omega
  refine ⟨missing,?_⟩
  cases ok : valid (discretionary cap keep) s with
  | false => rfl
  | true =>
    exact False.elim (missing (((criterion ..).mp ok _).mpr
      ((all_discretionary cap keep h _).mpr ⟨cap,by omega,Nat.le_refl _,rfl⟩)))

def considered (cap : Nat) : Gate := openCase (discretionary cap false) askP092

theorem smallest092 :
    answer (P092 [1,2,0,3,0,0,0,0,1,0,0]) [[1,1,0]] = some (readOne 1) ∧
    accepts (considered 2) [[1,1,0]] = false ∧
    answer (considered 2) [[1,1,0],[1,2,0]] = some .divided :=
  ⟨rfl,rfl,rfl⟩

theorem original092 :
    answer (P092 [1,3,0,3,0,0,0,0,1,0,0]) [[1,1,0],[1,2,0]] = some .divided ∧
    accepts (considered 3) [[1,1,0],[1,2,0]] = false ∧
    answer (considered 3) [[1,1,0],[1,2,0],[1,3,0]] = some .divided :=
  ⟨rfl,rfl,rfl⟩

end Narrow
end Ledger
