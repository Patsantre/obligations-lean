import Audit.BookExchangeCutsLaw
namespace Obligations.Audit.BookExchangeCuts
open ReciprocalPerformance BookSynallagma BookLodgeTrace BookLodging BookDepositCuts Deposit
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} (s : Exchange P A) (j : Journal) (f : File)

variable (d sent stop : Nat)

theorem due (i : Side) (le : 1 ≤ d) : mature s (rules .proportional) j d i :=
  ⟨⟨1,1,by decide⟩,rfl,le⟩

theorem overdue (lt : 1 < d) : late s (rules .proportional) j d .provider :=
  ⟨⟨1,1,by decide⟩,rfl,lt⟩

def vendor := delivered s j d - (paid s j d + amount f d)
def buyer := (min (s.count*s.unitPrice) (paid s j d + amount f d) - delivered s j d) / s.unitPrice

def rights :=
  (∀ p, pass s (rules .proportional) (view j f d) d .provider p ↔
    0 < p ∧ p ≤ vendor s j f d) ∧
  (∀ b, pass s (rules .proportional) (view j f d) d .customer b ↔
    0 < b ∧ b ≤ buyer s j f d) ∧
  (∀ p b, ¬ (pass s (rules .proportional) (view j f d) d .provider p ∧
    pass s (rules .proportional) (view j f d) d .customer b)) ∧
  remaining s (view j f d) .customer d = limit s j f d + vendor s j f d ∧
  protection s (rules .proportional) (view j f d) .customer .refuse none d =
    .ok ⟨limit s j f d,.unnecessary⟩

theorem rightsAt (lt : 1 < d) : rights s j f d := by
  have ds := fun i => due s (view j f d) d i (Nat.le_of_lt lt)
  have caps := limits s (rules .proportional) (view j f d) d rfl ds (fun _ => rfl)
  have v : delivered s (view j f d) d - paid s (view j f d) d = vendor s j f d := by
    rw [goods,money,vendor]
    have := (bounded s j d).1
    omega
  refine ⟨fun p => ?_,fun b => ?_,BookSynallagma.exclusive s (rules .proportional) _ d rfl ds
    (fun _ => rfl),?_,shield s _ _ d .refuse rfl (overdue s _ d lt) rfl⟩
  · rw [(caps p 0).1,v]
  · rw [(caps 0 b).2,goods,money,buyer]
  rw [← v]
  exact partition s _ _

def compatible (c : Nat) :=
  lawful s j f (rules .proportional) sent stop c ∧
  ∀ k, sent ≤ k → k ≤ stop → rights s j f k ∧
    ∀ p, pass s (rules .proportional) (view j f k) k .provider p ↔
      0 < p ∧ p + c ≤ remaining s (view j f k) .customer k ∧ p ≤ vendor s j f k

theorem compatibleExact (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (lt : 1 < sent) (ord : sent ≤ stop) (c : Nat) :
    compatible s j f sent stop c ↔ 0 < c ∧ c ≤ ceiling s j f sent stop := by
  have eq := lawfulExact s j f (rules .proportional) sent stop c q ok rfl
    (overdue s _ sent lt) rfl ord
  constructor
  · exact fun h => eq.mp h.1
  intro h
  refine ⟨eq.mpr h,fun k lo hi => ?_⟩
  have r := rightsAt s j f k (Nat.lt_of_lt_of_le lt lo)
  have bound := Nat.le_trans h.2 (dominates s j f sent stop q ok k lo hi)
  refine ⟨r,fun p => ?_⟩
  rw [r.1,r.2.2.2.1]
  omega

def whole (units : Nat) := compatible s j f sent stop (units*s.unitPrice)
theorem wholeExact (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (lt : 1 < sent) (ord : sent ≤ stop) (units : Nat) :
    whole s j f sent stop units ↔
    0 < units ∧ units ≤ ceiling s j f sent stop / s.unitPrice := by
  rw [whole,compatibleExact _ _ _ _ _ q ok lt ord,Nat.le_div_iff_mul_le s.positivePrice]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at p),h⟩
  exact fun h => ⟨Nat.mul_pos h.1 s.positivePrice,h.2⟩

end Obligations.Audit.BookExchangeCuts
