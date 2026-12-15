import Audit.BookExchangeCutsView
namespace Obligations.Audit.BookExchangeCuts
open ReciprocalPerformance BookSynallagma BookLodgeTrace BookLodging BookDepositCuts Deposit
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} (s : Exchange P A) (j : Journal) (f : File)

variable (sent stop : Nat)

theorem within (order : sent ≤ stop) :
    sent ≤ pivot f sent stop ∧ pivot f sent stop ≤ stop := by
  unfold pivot
  split
  · split
    · split
      · rename_i h
        exact ⟨Nat.le_pred_of_lt h.1,Nat.le_trans (Nat.pred_le _) h.2⟩
      exact ⟨order,Nat.le_refl _⟩
    omega
  omega

theorem dominates (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (d : Nat) (lo : sent ≤ d) (hi : d ≤ stop) :
    ceiling s j f sent stop ≤ limit s j f d := by
  unfold ceiling
  by_cases le : amount f d ≤ amount f stop
  · exact Nat.le_trans (Nat.min_le_left ..) (grows s j f d stop hi le)
  have p : f.lodged ≤ d ∧ seen f.events d .refundDebtor ≠ true := by
    apply Classical.byContradiction; intro u
    unfold amount at le
    rw [if_neg u] at le
    exact le (Nat.zero_le _)
  have r : seen f.events stop .refundDebtor = true := by
    apply Classical.byContradiction; intro u
    have t := Nat.le_trans p.1 hi
    simp [amount,p.1,p.2,u,t] at le
  obtain ⟨k,m,t⟩ := (visible f q ok stop _ (.inr rfl)).mp r
  have dk : d < k := Nat.lt_of_not_ge fun h =>
    p.2 ((visible f q ok d _ (.inr rfl)).mpr ⟨k,m,h⟩)
  have e : pivot f sent stop = k-1 := by
    cases w : q.phase <;> simp [stamp,w] at m
    subst k
    simp [pivot,ok,w,t,Nat.lt_of_le_of_lt lo dk]
  rw [e]
  have u : seen f.events (k-1) .refundDebtor ≠ true := by
    intro a
    obtain ⟨l,z,g⟩ := (visible f q ok _ _ (.inr rfl)).mp a
    rw [m] at z
    simp at z
    omega
  refine Nat.le_trans (Nat.min_le_right ..) (grows _ _ _ _ _ (by omega) ?_)
  have t' : f.lodged ≤ k-1 := by have := p.1; omega
  simp [amount,p.1,p.2,t',u]

theorem exactBound (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (order : sent ≤ stop) (cancelled : Nat) :
    fits s j f sent stop cancelled ↔ cancelled ≤ ceiling s j f sent stop := by
  constructor
  · intro h
    have a : cancelled ≤ limit s j f stop := (room ..).mp (h stop order (Nat.le_refl _))
    have u := within f sent stop order
    have b : cancelled ≤ limit s j f (pivot f sent stop) := (room ..).mp (h _ u.1 u.2)
    unfold ceiling
    omega
  exact fun h d lo hi => (room ..).mpr (Nat.le_trans h (dominates s j f sent stop q ok d lo hi))

theorem missed (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (order : sent ≤ stop) (c : Nat) :
    compatibleCut s (view j f stop) stop c ∧ ¬ fits s j f sent stop c ↔
    limit s j f (pivot f sent stop) < c ∧ c ≤ limit s j f stop := by
  rw [exactBound s j f sent stop q ok order,room]
  change c ≤ limit s j f stop ∧ ¬ c ≤ ceiling s j f sent stop ↔ _
  unfold ceiling
  omega

end Obligations.Audit.BookExchangeCuts
