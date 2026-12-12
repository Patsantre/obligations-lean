import Audit.AllocationGroups

/- Дополнительные равенства сумм могут пересекаться произвольно.
Их итоги не прибавляются к сумме основных групп. -/
namespace Obligations.Audit.AllocationOverlap
open AllocationSearch AllocationGroups AllocationSecurity
open ReturnCapacity (sum sum_eq sum_le distinct)
variable {I : Type} [DecidableEq I]

def width (b : Bounds I) (i : I) := b.high i - b.low i

def pivot (b : Bounds I) : List I → Option I
  | [] => none
  | i :: is => if b.low i < b.high i then some i else pivot b is

theorem found (b : Bounds I) (is : List I) (i : I) (h : pivot b is = some i) :
    i ∈ is ∧ b.low i < b.high i := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [pivot] at h
    split at h
    · cases h; exact ⟨.head _,by assumption⟩
    · exact ⟨.tail _ (ih h).1,(ih h).2⟩

theorem fixed (b : Bounds I) (is : List I) (h : pivot b is = none)
    (x y : I → Nat) (f : Fits is b x) (g : Fits is b y) : ∀ i ∈ is, x i = y i := by
  induction is with
  | nil => simp
  | cons j js ih =>
    rw [pivot] at h
    split at h
    · contradiction
    intro i m
    rcases List.mem_cons.mp m with rfl | k
    · have l := f i (.head _)
      have r := g i (.head _)
      omega
    · exact ih h (fun u t => f u (.tail _ t)) (fun u t => g u (.tail _ t)) i k

theorem smaller (is : List I) (i : I) (m : i ∈ is) (f g : I → Nat)
    (le : ∀ j, f j ≤ g j) (lt : f i < g i) : sum f is < sum g is := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [sum,sum]
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.add_lt_add_of_lt_of_le lt (sum_le js _ _ (fun k _ => le k))
    · exact Nat.add_lt_add_of_le_of_lt (le j) (ih h)

def mid (b : Bounds I) (i : I) := (b.low i + b.high i) / 2
def lower (b : Bounds I) (i : I) := band b i (b.low i) (mid b i)
def upper (b : Bounds I) (i : I) := band b i (mid b i + 1) (b.high i)

theorem shrink (b : Bounds I) (is : List I) (i : I) (h : pivot b is = some i) :
    sum (width (lower b i)) is < sum (width b) is ∧
    sum (width (upper b i)) is < sum (width b) is := by
  obtain ⟨m,lt⟩ := found _ _ _ h
  constructor <;> apply smaller is i m
  all_goals
    try intro j
    simp [width,lower,upper,band,mid] <;> (try split) <;> subst_vars <;> omega

theorem divide (is : List I) (b : Bounds I) (i : I) (x : I → Nat) :
    Fits is b x ↔ Fits is (lower b i) x ∨ Fits is (upper b i) x := by
  constructor
  · intro f
    by_cases h : x i ≤ mid b i
    · left
      intro j m
      have l := f j m
      by_cases e : j = i
      · subst j; simpa [lower,band] using And.intro l.1 h
      · simpa [lower,band,e] using l
    · right
      intro j m
      have l := f j m
      by_cases e : j = i
      · subst j; simpa [upper,band] using And.intro (Nat.lt_of_not_ge h) l.2
      · simpa [upper,band,e] using l
  · rintro (f|f) j m <;> have l := f j m <;>
      by_cases e : j = i <;> simp [lower,upper,band,e,mid] at l ⊢ <;> omega

def Correct {α : Type} (p : α → Prop) : Option α → Prop
  | none => ∀ x, ¬p x
  | some x => p x

def first {α : Type} (l : Option α) (r : Unit → Option α) :=
  match l with
  | none => r ()
  | some x => some x

theorem branch {α : Type} (p q t : α → Prop) (l : Option α) (r : Unit → Option α)
    (eq : ∀ x, t x ↔ p x ∨ q x) (hl : Correct p l) (hr : Correct q (r ())) :
    Correct t (first l r) := by
  cases l with
  | some x => exact (eq x).mpr (.inl hl)
  | none =>
    rw [first]
    cases h : r () with
    | some x => rw [h] at hr; exact (eq x).mpr (.inr hr)
    | none =>
      rw [h] at hr
      intro x hx
      exact ((eq x).mp hx).elim (hl x) (hr x)

variable (gs checks : List (Group I))

def Included := ∀ i ∈ fields checks, i ∈ fields gs

def Target (b : Bounds I) (x : I → Nat) :=
  Fits (fields gs) b x ∧ Balanced gs x ∧ Balanced checks x

def passes (x : I → Nat) := checks.all (fun g => decide (sum x g.1 = g.2))

theorem passes_iff (x : I → Nat) : passes checks x = true ↔ Balanced checks x := by
  simp only [passes,List.all_eq_true,decide_eq_true_eq,Balanced]

def solve : Nat → Bounds I → Option (I → Nat)
  | 0,_ => none
  | n+1,b =>
    if ready gs b && ready checks b then
      if passes checks (assemble b gs) then some (assemble b gs)
      else match pivot b (fields checks) with
        | none => none
        | some i => first (solve n (lower b i)) (fun _ => solve n (upper b i))
    else none

theorem verified (d : distinct (fields gs)) (inc : Included gs checks)
    (n : Nat) (b : Bounds I) (fuel : sum (width b) (fields checks) < n) :
    Correct (Target gs checks b) (solve gs checks n b) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [solve]
    split
    case inr =>
      rename_i h
      rintro x ⟨fit,bal,extra⟩
      apply h
      simp only [Bool.and_eq_true]
      exact ⟨available gs b x fit bal,available checks b x (fun i m => fit i (inc i m)) extra⟩
    rename_i ok
    obtain ⟨f,t⟩ := construct gs b d (by simp only [Bool.and_eq_true] at ok; exact ok.1)
    split
    · rename_i h
      exact ⟨f,t,(passes_iff ..).mp h⟩
    rename_i bad
    cases h : pivot b (fields checks) with
    | none =>
      rintro x ⟨fit,_,extra⟩
      have eq := fixed _ _ h (assemble b gs) x (fun i m => f i (inc i m))
        (fun i m => fit i (inc i m))
      apply bad
      apply (passes_iff ..).mpr
      intro g m
      exact (sum_eq _ _ _ (fun i k => eq i (subset checks g m i k))).trans (extra g m)
    | some i =>
      obtain ⟨l,r⟩ := shrink _ _ _ h
      refine branch _ _ _ _ _ ?_ (ih (lower b i) (by omega)) (ih (upper b i) (by omega))
      intro x
      simp only [Target,divide (fields gs) b i x,or_and_right]

def run (b : Bounds I) := solve gs checks (sum (width b) (fields checks) + 1) b

end Obligations.Audit.AllocationOverlap
