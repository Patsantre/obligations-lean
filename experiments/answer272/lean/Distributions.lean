import Conditions
import Correct
import Shares
import Sureties
import Security

/-! Независимые ограничения задают множество, допустимое при одной
и той же версии первичных фактов. Для приёма нужны все решения. -/
namespace Ledger
namespace Allocation
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem in_loop (x n : Nat) (s : Row) : x ∈ List.range.loop n s ↔ x < n ∨ x ∈ s := by
  induction n generalizing s with
  | zero => simp [List.range.loop,Nat.not_lt_zero]
  | succ n ih =>
    rw [List.range.loop,ih,List.mem_cons,← or_assoc]
    have h : x < n ∨ x = n ↔ x < n+1 := by omega
    rw [h]

theorem in_range (x n : Nat) : x ∈ List.range n ↔ x < n := by
  simp [List.range,in_loop]

def interval (lo hi : Nat) (choices : Nat → Pattern) : Menu :=
  ⟨choices lo,(List.range (hi-lo)).map (fun j => choices (lo+1+j))⟩

theorem interval_iff (lo hi : Nat) (choices : Nat → Pattern) (ok : lo ≤ hi) (r : Row) :
    Licensed (interval lo hi choices) r ↔
    ∃ n, lo ≤ n ∧ n ≤ hi ∧ r = solution (choices n) := by
  simp only [Licensed,fits_iff,interval,Menu.all,List.mem_cons,List.mem_map,in_range]
  constructor
  · rintro ⟨p,h,e⟩
    rcases h with a|⟨i,lt,b⟩
    · subst p; exact ⟨lo,Nat.le_refl _,ok,e⟩
    · subst p; exact ⟨lo+1+i,by omega,by omega,e⟩
  · rintro ⟨i,ge,le,e⟩
    refine ⟨choices i,?_,e⟩
    by_cases h : i = lo
    · exact Or.inl (congrArg _ h)
    · exact Or.inr ⟨i-(lo+1),by omega,congrArg _ (by omega)⟩

/-- P057. Оба платежа по диагонали. Указаны четыре независимых
требования к полям матрицы по итогам строк и столбцов. -/
def Matrix (x y : Nat) (r : Row) : Prop :=
  ∃ a b c d s, r = [a,b,c,d,s] ∧
   a+b+x = 3 ∧ c+d+y = 2 ∧ a+c+x = 2 ∧ b+d+y = 3 ∧ s = a+b+c+d

theorem matrix_value (x y n : Nat) :
    solution (matrixRow x y n) = [n-x,3-n,2-n,n-y,5-(x+y)] := rfl

theorem diagonal (x y : Nat) (hx : x ≤ 2) (hy : y ≤ 2) (r : Row) :
    Licensed (matrices x y) r ↔ Matrix x y r := by
  change Licensed (interval (max x y) 2 (matrixRow x y)) r ↔ _
  rw [interval_iff _ _ _ (by omega)]
  simp only [matrix_value]
  constructor
  · rintro ⟨n,ge,le,rfl⟩
    exact ⟨_,_,_,_,_,rfl,by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,d,s,rfl,h1,h2,h3,_,h5⟩
    refine ⟨a+x,by omega,by omega,?_⟩
    simp [List.cons.injEq]
    omega

theorem check_matrix (x y : Nat) (hx : x ≤ 2) (hy : y ≤ 2) (s : Sheet) :
    valid (matrices x y) s = true ↔ ∀ r, r ∈ s ↔ Matrix x y r := by
  simp only [criterion,Exact,diagonal x y hx hy]

/-- P104. Ограничены оба исходных долга и общий расход.
Остались либо нулевые долги, либо исчерпан весь доступный бюджет. -/
def Offsets (a b credit : Nat) (r : Row) : Prop :=
  ∃ x y used, r = [x,y,used] ∧ x ≤ a ∧ y ≤ b ∧
    x+y+used = a+b ∧ used ≤ credit ∧ (used = credit ∨ x+y = 0)

def offLine (a b credit x : Nat) : Pattern :=
  [mark x,balance (a+b-credit) 0,sumLeft (a+b) 0 1]

theorem off_value (a b credit x : Nat) :
    solution (offLine a b credit x) =
    [x,a+b-credit-x,a+b-(x+(a+b-credit-x))] := rfl

theorem shared_budget (a b credit : Nat) (r : Row) :
    Licensed (offsets a b credit) r ↔ Offsets a b credit r := by
  change Licensed (interval (a-credit) (min a (a+b-credit)) (offLine a b credit)) r ↔ _
  rw [interval_iff _ _ _ (by omega)]
  simp only [off_value]
  constructor
  · rintro ⟨n,ge,le,rfl⟩
    exact ⟨_,_,_,rfl,by omega,by omega,by omega,by omega,by omega⟩
  · rintro ⟨x,y,z,rfl,h1,h2,h3,h4,h5⟩
    refine ⟨x,by omega,by omega,?_⟩
    simp [List.cons.injEq]
    omega

theorem check_shared (a b credit : Nat) (s : Sheet) :
    valid (offsets a b credit) s = true ↔ ∀ r, r ∈ s ↔ Offsets a b credit r := by
  simp only [criterion,Exact,shared_budget]

theorem common_budget (a b credit : Nat) :
    Consensus (offsets a b credit) (inspectOne 2) (readOne (min (a+b) credit)) := by
  intro r h
  obtain ⟨x,y,z,rfl,_,_,h3,h4,h5⟩ := (shared_budget ..).mp h
  change readOne z = _
  exact congrArg _ (by omega)


theorem applied057 (t : Time) (x y : Nat) (hx : x ≤ 2) (hy : y ≤ 2) (s : Sheet) :
    accepts (factsP057 t x y askP057) s = true ↔ ∀ r, r ∈ s ↔ Matrix x y r :=
  check_matrix x y hx hy s

theorem applied104 (t : Time) (a b c : Nat) (s : Sheet) :
    accepts (factsP104 t a b c askP104) s = true ↔ ∀ r, r ∈ s ↔ Offsets a b c r :=
  check_shared a b c s

theorem answered104 (t : Time) (a b c : Nat) (s : Sheet)
    (ok : accepts (factsP104 t a b c askP104) s = true) :
    answer (factsP104 t a b c askP104) s = some (readOne (min (a+b) c)) := by
  have h : valid (offsets a b c) s = true := ok
  have e := (uniform h (inspectOne 2) (readOne (min (a+b) c)) (by simp [readOne])).mpr
    (common_budget a b c)
  simp only [factsP104,openCase,answer,h,if_true,askP104,e]

theorem singleton_iff (p : Pattern) (r : Row) : Licensed (rule p) r ↔ r = solution p := by
  simp [Licensed,Menu.all,rule,fits_iff]

/-- P064. В целых единицах два несущих потерю участника отличаются
не более чем на единицу. Третий платит только взысканное. -/
def Fair (loss : Nat) (r : Row) : Prop :=
  ∃ a b c, r = [a,b,c] ∧ a+b+c = 120 ∧ c+loss = 40 ∧ a ≤ b+1 ∧ b ≤ a+1
def partLine (loss n : Nat) : Pattern :=
  [share (80+n) 2,balance (80+loss) 0,left 40 loss]
theorem part_value (loss n : Nat) : solution (partLine loss n) =
    [(80+n)/2,80+loss-(80+n)/2,40-loss] := rfl

theorem rounding (loss : Nat) (h : loss ≤ 40) (r : Row) :
    Licensed (alternatives (partLine loss loss) (partLine loss (loss+1))) r ↔ Fair loss r := by
  unfold alternatives
  rw [join_iff,singleton_iff,singleton_iff,part_value,part_value]
  constructor
  · rintro (rfl|rfl) <;> exact ⟨_,_,_,rfl,by omega,by omega,by omega,by omega⟩
  · rintro ⟨a,b,c,rfl,ht,hs,ha,hb⟩
    simp [List.cons.injEq]
    omega

theorem applied064 (t : Time) (loss : Nat) (h : loss ≤ 40) (s : Sheet) :
    accepts (factsP064 t loss askP064) s = true ↔ ∀ r, r ∈ s ↔ Fair loss r := by
  change valid (alternatives (partLine loss loss) (partLine loss (loss+1))) s = true ↔ _
  simp only [criterion,Exact,rounding loss h]

/-- P092. Здесь только строгое уменьшение при наличии оснований,
положительный целочисленный результат и не менее двух единиц до него. -/
def reduction (r : Row) (charge : Nat) := ∃ x, 0 < x ∧ x < charge ∧ r = [1,x,0]
def reductionLine (x : Nat) : Pattern := [unit,mark x,zero]

theorem reductions (cap : Nat) (floorRule : Bool) (hc : 2 ≤ cap) (r : Row) :
    Licensed (awardOptions cap floorRule) r ↔ reduction r cap := by
  have a : awardOptions cap floorRule = interval 1 (cap-1) reductionLine := by
    unfold awardOptions interval
    simp only [if_neg (show ¬cap ≤ 1 by omega),show cap-1-1 = cap-2 by omega]
    rfl
  rw [a,interval_iff _ _ _ (by omega)]
  unfold reduction
  apply exists_congr
  intro x
  have z : solution (reductionLine x) = [1,x,0] := rfl
  rw [z]
  simp only [show 1 ≤ x ↔ 0 < x by omega, show x ≤ cap-1 ↔ x < cap by omega]

theorem applied092 (t : Time) (a b c d e : Nat) (charge : 2 ≤ t.cut)
    (grounds : (if on a then [c,b,d,e] else [c]).all on = true) (s : Sheet) :
    accepts (factsP092 t a b c d e askP092) s = true ↔
    ∀ r, r ∈ s ↔ reduction r t.cut := by
  simp only [factsP092,grounds,if_true,openCase,accepts,criterion,Exact,reductions _ _ charge]

end Allocation
end Ledger
