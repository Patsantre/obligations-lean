import Audit.SanctionProjection

namespace Obligations.Audit.SanctionProjection
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive InterestPaymentEvidence Repeated
open Repeated.AwardsLedger (Snapshot view Observation)
open AwardArchive (Request)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)

def Joint (n : Nat) :=
  let g := view h s
  Witness PenaltyConsistency.model (g.tariffAssessment terms) (some g.assessment.history.accrued) ∧
  Witness PenaltyConsistency.court g.assessment (some n) ∧
  (s.ledger.file.penalty.isSome → g.readFiled s.ledger.file = .ok n) ∧
  Agree h s rows t price n ∧
  ∃ v, balances g s.ledger.file t n = .ok v ∧
    r.observed.holds (.settled n v.penalty v.damages)

def observed (q : Observation) (b l : Nat) (p : AmountsDue) (n : Nat) :=
  let fine := (separate n l p.penalty p.damages).1
  let rest := (separate b l p.interest p.damages).2
  q.penalty fine ∧ q.damages (rest-fine) ∧ q.total rest

theorem observed_interval (q : Observation) (b l : Nat) (p : AmountsDue) :
    NatInterval (observed q b l p) := by
  have mono (x y : Nat) (le : x ≤ y) :
      (separate x l p.penalty p.damages).1 ≤ (separate y l p.penalty p.damages).1 := by
    simp only [separate,DefaultInterestConsistency.applyPayments]
    omega
  intro x y z xy yz left right
  obtain ⟨fine,loss,_⟩ := q.intervals
  exact ⟨fine _ _ _ (mono _ _ xy) (mono _ _ yz) left.1 right.1,
    loss _ _ _ (Nat.sub_le_sub_left (mono _ _ yz) _) (Nat.sub_le_sub_left (mono _ _ xy) _)
      right.2.1 left.2.1,left.2.2⟩

theorem joint_iff (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price))
    (n : Nat) :
    Joint h terms r s rows t price n ↔ s.range.admits (some n) ∧
      test price.awarded price.accrued.amount s.ledger.loss.net (totals rows) n ∧
      observed r.observed price.accrued.amount s.ledger.loss.net (totals rows) n := by
  have range := CourtCappedHistory.numeric_available (view h s) terms s.ledger.file ok.facts ok.rangeOk n
  rw [range,← agree_iff _ _ _ _ _ _ _ _ ok rated valid]
  have obs (agree : Agree h s rows t price n) :
      (∃ v, balances (view h s) s.ledger.file t n = .ok v ∧
        r.observed.holds (.settled n v.penalty v.damages)) ↔
      observed r.observed price.accrued.amount s.ledger.loss.net (totals rows) n := by
    obtain ⟨v,out,read,fw,iw,_,damages⟩ := agree
    have d := Except.ok.inj ((interest_value _ _ _ _ _ iw).2.symm.trans damages)
    unfold observed
    rw [← fine_value _ _ _ _ fw,d]
    simp only [Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨u,other,check⟩
      cases Except.ok.inj (other.symm.trans read)
      exact check
    · exact fun check => ⟨v,read,check⟩
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨a,b,c⟩,d,(obs d).mp e⟩
  · rintro ⟨⟨a,b,c⟩,d,e⟩
    exact ⟨a,b,c,d,(obs d).mpr e⟩

theorem joint_interval (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price)) :
    NatInterval (Joint h terms r s rows t price) := by
  intro x y z xy yz left right
  have eq := joint_iff _ _ _ _ _ _ _ _ ok rated valid
  obtain ⟨lx,tx,ox⟩ := (eq x).mp left
  obtain ⟨lz,tz,oz⟩ := (eq z).mp right
  exact (eq y).mpr ⟨between s.range (x+1) (y+1) (z+1) (Nat.succ_le_succ xy)
    (Nat.succ_le_succ yz) lx lz,convex _ _ _ _ x y z xy yz tx tz,
    observed_interval _ _ _ _ x y z xy yz ox oz⟩

theorem shared_award (requests : I → Request) (snap : I → Snapshot K P)
    (journal : I → List (Receipt K P)) (prices : I → DefaultInterest.Priced)
    (accepted : ∀ j, load h terms f (requests j) = .ok (snap j,journal j)) (j₀ : I)
    (rated : ∀ j, Priced (view h (snap j)) (snap j).ledger.file t (prices j))
    (valid : ∀ j, (DefaultInterestConsistency.model K P).admissible
      (interestCase (snap j) (journal j) t (prices j))) :
    let fits := fun j => Joint h terms (requests j) (snap j) (journal j) t (prices j)
    (∃ n, ∀ j, fits j n) ↔ Pairwise fits := by
  intro fits
  constructor
  · rintro ⟨n,all⟩ j k
    exact ⟨n,all j,all k⟩
  intro pairs
  have intervals : ∀ j, NatInterval (fits j) := fun j =>
    joint_interval _ _ _ _ _ _ _ _ (loaded _ _ _ _ _ _ (accepted j)) (rated j) (valid j)
  have limit (n) (w : fits j₀ n) : n ≤ h.assessment.history.accrued.amount := w.2.1.1.2.2.1
  obtain ⟨n,_,all⟩ := shared_nat_of_pairs fits _ intervals (clip fits j₀ _ limit intervals pairs)
  exact ⟨n,all⟩

end Obligations.Audit.SanctionProjection
