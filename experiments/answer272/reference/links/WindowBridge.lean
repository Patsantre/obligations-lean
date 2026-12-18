import CompareLaw
namespace After
open Ledger Ledger.Allocation
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem last_day (s n : Nat) (hs : s ≤ 1) :
    (B5.WindowTest.calendar s).lastDay n = n + bit (on s && n == 19) := by
  let cal := B5.WindowTest.calendar s
  have definition : cal.closedDays = if s = 1 then [19] else [] := by
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with h|h <;> subst s <;> rfl
  change cal.lastDay n = _
  have bound := cal.firstOpenAtOrAfter n
  rw [definition] at bound
  obtain ⟨ge,op,first⟩ := bound
  by_cases mark : s = 1
  · by_cases k : n = 19
    · simp [mark] at op first
      have limit : cal.lastDay n ≤ 20 := by
        by_cases h : cal.lastDay n > 20
        · have := first 20 (by omega) h;omega
        · omega
      simp [on,bit,mark,k] at *
      omega
    · simp [mark] at first
      by_cases h : n < cal.lastDay n
      · have := first n (by omega) h;omega
      · simp [bit,k];omega
  · by_cases h : n < cal.lastDay n
    · have e := first n (by omega) h
      simp [mark] at e
    · simp [on,mark,bit];omega

theorem days137 (clause span : Nat) (hc : clause ≤ 1) :
    (B5.WindowTest.optionDays clause span).getD 5 = if on clause then span else 5 := by
  have h : clause = 0 ∨ clause = 1 := by omega
  rcases h with h|h <;> subst clause <;> rfl

theorem origin137 (c n s : Nat) (r : Row) :
    Has (Whole.examination c n s) r ↔ r = Whole.window c n s := by
  simp [Has,Whole.examination,Whole.window_link]

theorem at137 (a n s : Nat) (ha : a ≤ 1) (hs : s ≤ 1) :
    P137 [1,20,0,20,0,0,a,n,s] = factsP137 ⟨20,0,20,0,0⟩ a n s askP137 := by
  have b : a = 0 ∨ a = 1 := by omega
  have c : s = 0 ∨ s = 1 := by omega
  rcases b with b|b <;> subst a <;> rcases c with c|c <;> subst s <;> rfl

theorem agree137 (a n s : Nat) (ha : a ≤ 1) (hs : s ≤ 1) :
    Agrees (P137 [1,20,0,20,0,0,a,n,s]) (Whole.examination a n s) := by
  rw [at137 _ _ _ ha hs]
  let d := if on a then n else 5
  let last := 14+d+bit (on s && 14+d == 19)
  have win : Whole.window a n s =
      if between 1 d 30 then [1,15,last,bit (before last 20)] else [0,0,0,0] := by
    simp only [Whole.window,days137 a n ha,last_day s _ hs]
    change (if d == 0 || d > 30 then [0,0,0,0]
      else [1,15,last,Obligations.Audit.Trial272.bit (last < 20)]) = _
    have lastBit : Obligations.Audit.Trial272.bit (last < 20) = bit (before last 20) := by
      unfold Obligations.Audit.Trial272.bit bit before
      cases decide (last < 20) <;> rfl
    rw [lastBit]
    simp [between]
    split <;> split <;> first | rfl | omega
  apply law _ (by rfl) _ (Whole.examination_regular _ _ _)
  · intro r
    simp only [origin137,win,Branch.Entries,factsP137,openCase,singleton_iff]
    change (r = solution [holds (between 1 d 30),due (between 1 d 30) 15,
      due (between 1 d 30) last,holds (between 1 d 30 && before last 20)]) ↔ _
    cases between 1 d 30
    · change r = [0,0,min last 0,0] ↔ r = [0,0,0,0]
      simp
    · have minEq := Nat.min_self last
      change r = [1,15,min last last,bit (before last 20)] ↔ r = [1,15,last,bit (before last 20)]
      rw [minEq]
  · intro r hr k
    rw [origin137,win] at hr
    subst r
    simp only [factsP137,Reads,openCase]
    dsimp only [last,d]
    generalize (if on a then n else 5) = k1
    cases between 1 k1 30
    · change View.inapplicable = readOne k ↔ (none : Option Nat) = some k
      simp [readOne]
    · change readOne _ = readOne k ↔ some _ = some k
      simp [readOne]

end After
