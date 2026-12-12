import Audit.MeasuredSanctions

namespace Obligations.Audit.MeasuredDates
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest SanctionProjection SanctionJournal InterestPaymentEvidence Repeated
open Repeated.AwardsLedger (Snapshot view Observation)
open AwardArchive (Request)
open SanctionDates (Limits fits)
open MeasuredSanctions

private theorem shape (a n z : Nat) (p : AmountsDue) :
    let v := allocate ⟨a,n,z⟩ p
    v.interest = min (a-p.interest) v.total ∧
    v.penalty = min (n-p.penalty) (v.penalty+v.damages) := by
  have eq : allocate ⟨a,n,z⟩ p = combined a (a+n+z) n p := by
    unfold combined
    rw [show a+n+z-a-n = z by omega]
  rw [eq]
  exact ⟨combined_interest ..,combined_fine ..⟩

private theorem growth (a x y b c : Nat) (p : AmountsDue) (xy : x ≤ y) (le : x+b ≤ y+c) :
    let v := allocate ⟨a,x,b⟩ p
    let w := allocate ⟨a,y,c⟩ p
    v.interest ≤ w.interest ∧ v.penalty ≤ w.penalty ∧
    v.penalty+v.damages ≤ w.penalty+w.damages ∧ v.total ≤ w.total := by
  intro v w
  have total : v.total ≤ w.total := by
    dsimp only [v,w]
    rw [conservation,conservation]
    apply Nat.sub_le_sub_right
    simp only [AmountsDue.total]
    omega
  dsimp only [v,w] at total ⊢
  obtain ⟨vi,vp⟩ := shape a x b p
  obtain ⟨wi,wp⟩ := shape a y c p
  have rest : (allocate ⟨a,x,b⟩ p).penalty+(allocate ⟨a,x,b⟩ p).damages ≤ (allocate ⟨a,y,c⟩ p).penalty+(allocate ⟨a,y,c⟩ p).damages := by
    clear vp wp
    unfold AmountsDue.total at vi wi total
    omega
  refine ⟨?_,?_,rest,total⟩
  · clear vp wp
    omega
  · clear vi wi
    omega

private theorem middle (q : Observation) (extra : Limits) (a x y z b c d : Nat) (p : AmountsDue)
    (xy : x ≤ y) (yz : y ≤ z) (cb : c ≤ b) (dc : d ≤ c)
    (g : x+b ≤ y+c) (h : y+c ≤ z+d) (side : z ≤ p.penalty ∨ p.penalty ≤ x)
    (left : fits q extra (allocate ⟨a,x,b⟩ p)) (right : fits q extra (allocate ⟨a,z,d⟩ p)) :
    fits q extra (allocate ⟨a,y,c⟩ p) := by
  obtain ⟨i,j,k,l⟩ := growth a x y b c p xy g
  obtain ⟨u,v,w,t⟩ := growth a y z c d p yz h
  obtain ⟨p₁,d₁,r₁,i₁,t₁⟩ := left
  obtain ⟨p₂,d₂,r₂,i₂,t₂⟩ := right
  refine ⟨q.intervals.1 _ _ _ j v p₁ p₂,?_,q.intervals.2.2 _ _ _ k w r₁ r₂,
    extra.intervals.1 _ _ _ i u i₁ i₂,extra.intervals.2 _ _ _ l t t₁ t₂⟩
  clear i j k l u v w t
  rcases side with low | high
  · apply q.intervals.2.1 _ _ _ _ _ d₁ d₂ <;> simp only [allocate] <;> omega
  · apply q.intervals.2.1 _ _ _ _ _ d₂ d₁ <;> simp only [allocate] <;> omega

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (t : Terms K P)
variable (r : Request) (s : Snapshot K P) (rows : List (Receipt K P))
  (price : DefaultInterest.Priced) (limits : Limits)

theorem between (x y z : Nat) (xy : x ≤ y) (yz : y ≤ z)
    (side : z ≤ sumCredits rows .paidPenalty ∨ sumCredits rows .paidPenalty ≤ x)
    (left : allowed r s rows price limits (some x)) (right : allowed r s rows price limits (some z)) :
    allowed r s rows price limits (some y) := by
  obtain ⟨lx,b,bx,ox⟩ := left
  obtain ⟨rz,d,dz,oz⟩ := right
  have mid := ResidualAward.shrink _ _ _ bx (uncovered s price y) (by unfold uncovered; omega)
  have last := ResidualAward.shrink _ _ _ bx (uncovered s price z) (by unfold uncovered; omega)
  have self := ResidualAward.shrink _ _ _ bx _ (Nat.le_refl _)
  rw [dz] at last
  rw [bx] at self
  have ex := Except.ok.inj self
  have ez := Except.ok.inj last
  unfold uncovered at ex ez
  refine ⟨Repeated.between s.range (x+1) (y+1) (z+1) (by omega) (by omega) lx rz,_,mid,?_⟩
  apply middle r.observed limits price.awarded x y z b (min (uncovered s price y) b) d
    (totals rows) xy yz _ _ _ _ side ox oz <;> unfold uncovered <;> omega

variable (requests : I → Request) (snap : I → Snapshot K P) (rs : I → List (Receipt K P))
  (prices : I → DefaultInterest.Priced) (bounds : I → Limits)

def segment (cap k : Nat) (i : I) (n : Nat) :=
  k ≤ n ∧ n ≤ cap ∧ (k < ResidualArchive.paid rs i → n ≤ ResidualArchive.paid rs i) ∧
  allowed (requests i) (snap i) (rs i) (prices i) (bounds i) (some n)

theorem numeric (cap : Nat) (i₀ : I) :
    (∃ n, n ≤ cap ∧ ∀ i, allowed (requests i) (snap i) (rs i) (prices i) (bounds i) (some n)) ↔
      ∃ k, ResidualArchive.Start rs k ∧ k ≤ cap ∧
        Pairwise (segment requests snap rs prices bounds cap k) := by
  constructor
  · rintro ⟨n,limit,all⟩
    obtain ⟨k,hk,le,prev⟩ := ResidualArchive.start_exists rs n
    have mem (i) : segment requests snap rs prices bounds cap k i n := by
      refine ⟨le,limit,?_,all i⟩
      intro hi
      have := prev i
      omega
    exact ⟨k,hk,by omega,fun i j => ⟨n,mem i,mem j⟩⟩
  · rintro ⟨k,_,_,pairs⟩
    have intervals (i) : NatInterval (segment requests snap rs prices bounds cap k i) := by
      rintro x y z xy yz ⟨lo,_,_,left⟩ ⟨_,hi,last,right⟩
      refine ⟨Nat.le_trans lo xy,Nat.le_trans yz hi,fun e => Nat.le_trans yz (last e),?_⟩
      apply between _ _ _ _ _ x y z xy yz _ left right
      change z ≤ ResidualArchive.paid rs i ∨ ResidualArchive.paid rs i ≤ x
      omega
    obtain ⟨n,limit,all⟩ := shared_nat_of_pairs _ cap intervals
      (clip _ i₀ cap (fun _ v => v.2.1) intervals pairs)
    exact ⟨n,limit,fun i => (all i).2.2.2⟩

theorem joint_iff
    (accepted : ∀ i, ResidualArchive.load h terms f (requests i) = .ok (snap i,rs i)) (i₀ : I)
    (rated : ∀ i, Priced (view h (snap i)) (snap i).ledger.file t (prices i)) :
    (∃ x, ∀ i, Verified h terms f (requests i) (snap i) (rs i) t (prices i) (bounds i) x) ↔
      (∀ i, allowed (requests i) (snap i) (rs i) (prices i) (bounds i) none) ∨
      ∃ k, ResidualArchive.Start rs k ∧ k ≤ h.assessment.history.accrued.amount ∧
        Pairwise (segment requests snap rs prices bounds h.assessment.history.accrued.amount k) := by
  have ok := fun i => ResidualArchive.loaded _ _ _ _ _ _ (accepted i)
  have eq := fun i => exact_result _ _ _ _ _ _ _ _ (bounds i) (ok i) (rated i)
  rw [← numeric _ _ _ _ _ _ i₀]
  constructor
  · rintro ⟨_ | n,w⟩
    · exact .inl (fun i => (eq i _).mp (w i))
    · have all := fun i => (eq i _).mp (w i)
      have court := ((CourtCappedHistory.numeric_available _ _ _ (ok i₀).facts
        (ok i₀).rangeOk n).mp (all i₀).1).2.1
      exact .inr ⟨n,court.1.2.2.1,all⟩
  · rintro (gap | ⟨n,_,all⟩)
    · exact ⟨none,fun i => (eq i _).mpr (gap i)⟩
    · exact ⟨some n,fun i => (eq i _).mpr (all i)⟩

/-- Для установленных мер в том же архиве не требуется заранее
предполагать ни один допустимый размер присуждения. -/
theorem all_dates
    (accepted : ∀ i, ResidualArchive.load h terms f (requests i) = .ok (snap i,rs i)) (i₀ : I)
    (rated : ∀ i, Priced (view h (snap i)) (snap i).ledger.file t (prices i))
    (free : ∀ i, (requests i).observed = AwardArchive.unrestricted)
    (known : ∀ i, full (snap i) ∨ ∃ v, attached (snap i) v) :
    ∃ x, ∀ i, Verified h terms f (requests i) (snap i) (rs i) t (prices i) SanctionDates.unrestricted x := by
  obtain ⟨x,all⟩ := ResidualClause.common _ _ _ _ _ _ accepted i₀
  refine ⟨x,fun i => ?_⟩
  have ok := ResidualArchive.loaded _ _ _ _ _ _ (accepted i)
  apply (exact_result _ _ _ _ _ _ _ _ _ ok (rated i) x).mpr
  refine ⟨all i,?_⟩
  cases x with
  | none =>
    change (requests i).observed.gapAllowed
    rw [free]
    trivial
  | some n =>
    let s := snap i
    let loss := uncovered s (prices i) n
    have determined : ∃ z, s.ledger.file.boundedDamages loss s.cut s.known = .ok z := by
      rcases known i with mode | ⟨c,found⟩
      · refine ⟨loss,?_⟩
        dsimp only [s]
        simp only [File.boundedDamages,mode.1,mode.2]
        rfl
      · obtain ⟨eq,valid⟩ := (ResidualClause.extract_iff ..).mp found
        have result := LiabilityCapConsistency.amount_result c loss s.cut s.known valid
        rw [eq] at result
        exact ⟨_,result⟩
    obtain ⟨z,result⟩ := determined
    refine ⟨z,ResidualAward.same _ _ _ result,?_⟩
    rw [free]
    exact ⟨trivial,trivial,trivial,trivial,trivial⟩

end Obligations.Audit.MeasuredDates
