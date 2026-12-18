import Filed
import Laws

namespace Whole
open B5.WindowTest B5.GuardCases
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem oneBranch (f : Row → Bool) (q : Row → Option Nat) (r : Row) :
    valid ⟨[false],fun _ => f,q⟩ [r] = f r := by
  simp [valid,backed,covers,List.isEmpty]

theorem examination_link (a n s : Nat) (r : Row) :
    valid (examination a n s) [r] = precise a n s r :=
  oneBranch _ _ _

theorem deposit_link (c e x : Nat) (r : Row) :
    valid (deposit c e x) [r] = reserve c e x r :=
  oneBranch _ _ _

theorem suspension_link (p c t : Nat) (s : Sheet) :
    valid (suspension c p t) s = cover p c t s := by
  simp [valid,backed,covers,suspension,bit,cover,List.isEmpty,Bool.and_assoc]

theorem suspension_regular (p c t : Nat) :
    Regular (suspension c p t) := by
  apply regular_of_graph (a:=suspension c p t) (fun b => B5.schedule c p t (bit b)) (by simp [suspension])
  exact fun b _ r => pathIff p c t (bit b) r

theorem deposit_regular (c e x : Nat)
    (h : 5 ≤ c → x + (if e = 5 then 8 else 0) ≤ 10) : Regular (deposit c e x) := by
  apply regular_of_graph (a:=deposit c e x) (fun _ => B5.repay c e x) (by simp [deposit])
  intro b _ r
  change reserve c e x r = true ↔ r = _
  rcases r with _|⟨hold,_|⟨due,_|⟨ret,_|⟨used,_|⟨close,_|⟨z,l⟩⟩⟩⟩⟩⟩
  all_goals try simp [reserve,B5.repay]
  simpa [reserve,B5.repay] using (reserveExact c e x hold due ret used close).trans (and_iff_right h)

def window (clause n shut : Nat) : Row :=
  let d := (optionDays clause n).getD 5
  let last := (calendar shut).lastDay (14+d)
  if d == 0 || d > 30 then [0,0,0,0]
  else [1,15,last,Obligations.Audit.Trial272.bit (last < 20)]

theorem window_link (clause n shut : Nat) (r : Row) :
    precise clause n shut r = true ↔ r = window clause n shut := by
  unfold precise validDates window
  dsimp only
  split
  · simp
  · rcases r with _|⟨k,_|⟨x,_|⟨y,_|⟨b,_|⟨z,l⟩⟩⟩⟩⟩
    all_goals try simp
    rcases k with _|_|k
    all_goals simp [checkLeast,leastDay]
    constructor
    · rintro ⟨⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem examination_regular (a n s : Nat) : Regular (examination a n s) := by
  apply regular_of_graph (a:=examination a n s) (fun _ => window a n s) (by simp [examination])
  exact fun _ _ r => window_link a n s r

theorem deposit_prepared {c e x : Nat} {a : Rule} (h : deposited c e x = .ok a) : Regular a := by
  unfold deposited at h
  generalize hz : (if e == 5 then 8 else 0 : Nat) = z at h
  split at h
  · contradiction
  rename_i good
  injection h with eq
  rw [← eq]
  apply deposit_regular
  rw [← hz] at good
  simpa using good

theorem charge_prepared {clause biz day paid : Nat} {a : Rule}
    (h : charge clause biz day paid = .ok a) : Regular a := by
  unfold charge at h
  split at h
  · contradiction
  exact Interest.admitted h

theorem account_prepared {g o d service statement asOf known : Nat} {m : Reading} {a : Rule}
    (h : account g o d service statement asOf known m = .ok a) : Regular a :=
  Transfer.admitted h

/-- Проверка закрывает весь переход от вектора получателя к отношению
между версиями фактов и строками. -/
theorem prepared_regular {kind : Form} {v : Row} {a : Rule}
    (h : prepare kind v = .ok a) : Regular a := by
  unfold prepare at h
  split at h
  · split at h
    · injection h with ht
      rw [← ht]
      exact examination_regular ..
    · contradiction
  · split at h
    · injection h with ht
      rw [← ht]
      exact suspension_regular ..
    · contradiction
  · split at h
    · exact deposit_prepared h
    · contradiction
  · exact charge_prepared h
  · split at h <;> first | exact account_prepared h | contradiction
  · contradiction

theorem whole_answer {kind : Form} {v : Row} {a : Rule}
    (h : prepare kind v = .ok a) :
    (∃ s, valid a s = true) ∧
    (∀ s, valid a s = true ↔ Exact a s) ∧
    (∀ s t, valid a s = true → valid a t = true →
      (∀ r, r ∈ s ↔ r ∈ t) ∧ common a.see s = common a.see t) := by
  have reg := prepared_regular h
  exact ⟨reg.exists_valid,reg.criterion,fun _ _ hs ht => reg.unique hs ht⟩

end Whole
