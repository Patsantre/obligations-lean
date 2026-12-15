import Audit.BookEarlyRegisterRow
namespace Obligations.Audit.BookEarlyRegister
open PerformanceTerm TimingOfSale EarlyPerformanceConsistency Consistency
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
open PaymentAllocation SubstitutePerformance

def cash (w : Window) : Sales String String Nat :=
  ⟨"К","Д",⟨"оплата",1,15,w.last,.unsecured⟩,⟨"иная",2,1,4,.unsecured⟩,by change "оплата" ≠ "иная"; decide⟩

def payer (w : Window) (d : Nat) : Case (cash w) :=
  ⟨⟨⟨⟨1500,0⟩,by change 1500 ≤ 15*100; decide,Nat.zero_le _⟩,{},{}⟩,.first,"Т",
    by change "Т" ≠ "Д"; decide,by change "Т" ≠ "К"; decide,
    ⟨.money (decide (w.last < d)),.creditorKnewOrShouldKnow,.absent,false,true⟩,
    ⟨_,rfl⟩,.statutoryTransfer,none⟩

variable (w : Window) (v : Version) (b : Bool) (d : Nat)
def offerCase := withPaymentPeriod (payer w d) w rfl 0 (Nat.zero_le _) (mode v b)
def offset : Setoff (offerCase w v b d) := ⟨1500,d,.received d,false⟩

def test (r : Row) :=
  resolves w v b d r ∧
    ((offset w v b d).eventAsOf d = some ⟨d,1500⟩ ↔ r.timing ≠ .earlyWithoutRight) ∧
    ((offset w v b d).eventAsOf d = none ↔ r.timing = .earlyWithoutRight)

theorem event :
    (offset w v b d).eventAsOf d =
      if (row w v b d).timing = .earlyWithoutRight then none else some ⟨d,1500⟩ := by
  have must : (payer w d).offer.mustAccept = true := by
    simp [payer,ThirdPartyPayment.Offer313.mustAccept]
  have crit := setoff_at_offer (payer w d) (hearing w v b d 0).history rfl
    (offset w v b d) (Nat.zero_le _) (Nat.le_refl d) must rfl (delivered := d) rfl (Nat.le_refl d)
  change ((offset w v b d).eventAsOf d).isSome = true ↔ (row w v b d).timing ≠ .earlyWithoutRight at crit
  by_cases k : (row w v b d).timing = .earlyWithoutRight
  · rw [if_pos k]
    cases e : (offset w v b d).eventAsOf d with
    | none => rfl
    | some y => exact False.elim (crit.mp (by rw [e];rfl) k)
  rw [if_neg k]
  have yes := crit.mpr k
  have ready : (offset w v b d).readyDay ≤ d := by
    unfold Setoff.eventAsOf at yes
    by_cases e : (offset w v b d).readyDay ≤ d
    · exact e
    simp [show (offset w v b d).declaration.day = some d from rfl,e] at yes
  have eq : (offset w v b d).readyDay = d :=
    Nat.le_antisymm ready (Nat.le_max_left d _)
  have t : (offerCase w v b d).total = 1500 := rfl
  have m : (offerCase w v b d).offer.mustAccept = true := must
  simp [Setoff.eventAsOf,eq,t,m,show (offset w v b d).declaration.day = some d from rfl,
    show (offset w v b d).barred = false from rfl,show (offset w v b d).activeAmount = 1500 from rfl]

theorem testExact (r : Row) : test w v b d r ↔ r = row w v b d := by
  rw [test,resolvesExact]
  refine ⟨fun h => h.1,?_⟩
  rintro rfl
  rw [event]
  split <;> simp_all

end Obligations.Audit.BookEarlyRegister
