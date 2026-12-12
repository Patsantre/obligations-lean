import Audit.SanctionParagraphs

namespace Obligations.Audit.SanctionDates
open Consistency Composition Damages CourtOffsetConsistency CourtInterestSettlement
open ResidualInterest ResidualArchive SanctionProjection InterestPaymentEvidence Repeated
open Repeated.AwardsLedger (Snapshot view Observation)
open AwardArchive (Request)
open SanctionParagraphs (Result)

structure Limits where
  interest : Nat → Prop
  total : Nat → Prop
  intervals : NatInterval interest ∧ NatInterval total

def unrestricted : Limits :=
  ⟨fun _ => True,fun _ => True,by unfold NatInterval; exact ⟨by intros; trivial,by intros; trivial⟩⟩

def fits (q : Observation) (extra : Limits) (v : AmountsDue) :=
  q.penalty v.penalty ∧ q.damages v.damages ∧ q.total (v.penalty+v.damages) ∧
  extra.interest v.interest ∧ extra.total v.total

structure Ordered (x y : AmountsDue) : Prop where
  interest : x.interest ≤ y.interest
  penalty : x.penalty ≤ y.penalty
  damages : y.damages ≤ x.damages
  rest : x.penalty+x.damages ≤ y.penalty+y.damages
  total : x.total ≤ y.total

private theorem rest_mono (x y : AmountsDue) (k : Nat)
    (left : x.interest = min k x.total) (right : y.interest = min k y.total)
    (le : x.total ≤ y.total) : x.penalty+x.damages ≤ y.penalty+y.damages := by
  unfold AmountsDue.total at *
  omega

private theorem min_mono {a b c d : Nat} (ab : a ≤ b) (cd : c ≤ d) : min a c ≤ min b d := by omega
private theorem max_mono {a b : Nat} (l : Nat) (ab : a ≤ b) : max a l ≤ max b l := by omega

theorem ordered (a l : Nat) (p : AmountsDue) (x y : Nat) (le : x ≤ y) :
    Ordered (combined a l x p) (combined a l y p) := by
  have total : (combined a l x p).total ≤ (combined a l y p).total := by
    rw [combined_total,combined_total]
    exact Nat.sub_le_sub_right (max_mono l (Nat.add_le_add_left le a)) _
  have rest := rest_mono _ _ _ (combined_interest a l x p) (combined_interest a l y p) total
  refine ⟨?_,?_,?_,rest,total⟩
  · rw [combined_interest,combined_interest]
    exact min_mono (Nat.le_refl _) total
  · rw [combined_fine a l x p,combined_fine a l y p]
    exact min_mono (Nat.sub_le_sub_right le _) rest
  · clear rest total
    simp only [combined,allocate]
    omega

theorem interval (q : Observation) (extra : Limits) (a l : Nat) (p : AmountsDue) :
    NatInterval (fun n => fits q extra (combined a l n p)) := by
  intro x y z xy yz left right
  have u := ordered a l p x y xy
  have v := ordered a l p y z yz
  obtain ⟨p₁,d₁,r₁,i₁,t₁⟩ := left
  obtain ⟨p₂,d₂,r₂,i₂,t₂⟩ := right
  exact ⟨q.intervals.1 _ _ _ u.penalty v.penalty p₁ p₂,
    q.intervals.2.1 _ _ _ v.damages u.damages d₂ d₁,
    q.intervals.2.2 _ _ _ u.rest v.rest r₁ r₂,
    extra.intervals.1 _ _ _ u.interest v.interest i₁ i₂,
    extra.intervals.2 _ _ _ u.total v.total t₁ t₂⟩

variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)
  (s : Snapshot K P) (rows : List (Receipt K P)) (t : Terms K P) (price : DefaultInterest.Priced)
  (extra : Limits)

def Verified : Option Nat → Prop
  | none => Outcome h f t price terms r s rows none
  | some n =>
    let m := SanctionParagraphs.model h terms f r s rows t price n
    let a := (view h s).assessment
    m.admissible a ∧ ∃ o, Witness m a o ∧ fits r.observed extra (o.journal rows)

def allowed (x : Option Nat) :=
  s.range.admits x ∧ match x with
  | none => r.observed.gapAllowed
  | some n => fits r.observed extra (combined price.awarded s.ledger.loss.net n (totals rows))

theorem exact_result (ok : Linked h terms f r s rows)
    (rated : Priced (view h s) s.ledger.file t price)
    (valid : (DefaultInterestConsistency.model K P).admissible (interestCase s rows t price))
    (x : Option Nat) :
    Verified h terms f r s rows t price extra x ↔ allowed r s rows price extra x := by
  cases x with
  | none =>
    have eq := ResidualArchive.verified_iff _ _ _ _ _ _ ok none
    simpa only [Verified,ResidualInterest.Outcome,allowed,ResidualArchive.Verified,ResidualAward.allowed,ok.observed] using eq
  | some n =>
    constructor
    · rintro ⟨admissible,o,w,check⟩
      rw [SanctionParagraphs.final_balance _ _ _ _ _ _ _ _ _ _ _ w] at check
      exact ⟨admissible.1.2.2.2,check⟩
    · rintro ⟨chosen,check⟩
      have ready := SanctionParagraphs.ready _ _ _ _ _ _ _ _ _ ok rated valid chosen
      obtain ⟨o,w⟩ := SanctionParagraphs.realizable _ _ _ _ _ _ _ _ _ _ ready
      refine ⟨ready,o,w,?_⟩
      rw [SanctionParagraphs.final_balance _ _ _ _ _ _ _ _ _ _ _ w]
      exact check

theorem choices_interval : NatInterval (fun n => allowed r s rows price extra (decode n)) := by
  intro x y z xy yz left right
  refine ⟨between _ x y z xy yz left.1 right.1,?_⟩
  obtain ⟨a,u⟩ := left
  obtain ⟨b,v⟩ := right
  cases x with
  | zero =>
    cases y with
    | zero => exact u
    | succ y =>
      cases z with
      | zero => omega
      | succ z => cases e : s.range <;> simp [e,decode,CourtAwardRange.Awards.admits] at a b
  | succ x =>
    cases y with
    | zero => omega
    | succ y =>
      cases z with
      | zero => omega
      | succ z => exact interval _ _ _ _ _ x y z (by omega) (by omega) u v

theorem pairs (requests : I → Request) (snap : I → Snapshot K P)
    (journal : I → List (Receipt K P)) (prices : I → DefaultInterest.Priced) (limits : I → Limits)
    (accepted : ∀ j, load h terms f (requests j) = .ok (snap j,journal j)) (j₀ : I)
    (rated : ∀ j, Priced (view h (snap j)) (snap j).ledger.file t (prices j))
    (valid : ∀ j, (DefaultInterestConsistency.model K P).admissible
      (interestCase (snap j) (journal j) t (prices j))) :
    let holds := fun j => Verified h terms f (requests j) (snap j) (journal j) t (prices j) (limits j)
    (∃ x, ∀ j, holds j x) ↔ Pairwise holds := by
  intro holds
  constructor
  · rintro ⟨x,all⟩ j k
    exact ⟨x,all j,all k⟩
  intro both
  let p := fun j n => holds j (decode n)
  have convex (j : I) : NatInterval (p j) := by
    have ok := loaded _ _ _ _ _ _ (accepted j)
    dsimp only [p,holds]
    simp only [exact_result _ _ _ _ _ _ _ _ _ ok (rated j) (valid j)]
    exact choices_interval (requests j) (snap j) (journal j) (prices j) (limits j)
  have pair : Pairwise p := by
    intro j k
    obtain ⟨x,l,r⟩ := both j k
    cases x with
    | none => exact ⟨0,l,r⟩
    | some n => exact ⟨n+1,l,r⟩
  have limit (v) (pass : p j₀ v) : v ≤ h.assessment.history.accrued.amount + 1 := by
    cases v with
    | zero => exact Nat.zero_le _
    | succ n =>
      have ok := loaded _ _ _ _ _ _ (accepted j₀)
      have chosen := (exact_result _ _ _ _ _ _ _ _ _ ok (rated j₀) (valid j₀) (some n)).mp pass
      have court := ((CourtCappedHistory.numeric_available _ _ _ ok.facts ok.rangeOk n).mp chosen.1).2.1
      exact Nat.succ_le_succ court.1.2.2.1
  obtain ⟨n,_,all⟩ := shared_nat_of_pairs p _ convex (clip p j₀ _ limit convex pair)
  exact ⟨decode n,all⟩

end Obligations.Audit.SanctionDates
