import Audit.GuaranteeVariants
import Audit.CourtAwardRange

namespace Obligations.Audit.Repeated
open Consistency Composition

variable {H R N C F O I : Type}

def Pairwise (p : I → O → Prop) := ∀ i j, ∃ o, p i o ∧ p j o
def Triples (p : I → O → Prop) := ∀ i j k, ∃ o, p i o ∧ p j o ∧ p k o

theorem Triples.pairs {p : I → O → Prop} (h : Triples p) : Pairwise p := by
  intro i j
  obtain ⟨o,l,r,_⟩ := h i j j
  exact ⟨o,l,r⟩

def Together (m : Model H R N C F O) (a : I → Assessment H R) :=
  ∃ o, ∀ i, Witness m (a i) o

/-- Отдельные оценки имеют собственные пределы. Достаточно
ограниченности одной из них, общей верхней границы не требуется. -/
theorem clip (p : I → Nat → Prop) (i₀ : I) (cap : Nat)
    (limit : ∀ v, p i₀ v → v ≤ cap) (convex : ∀ i, NatInterval (p i))
    (pairs : Pairwise p) : ∀ i j, ∃ v, v ≤ cap ∧ p i v ∧ p j v := by
  intro i j
  obtain ⟨w,l,r⟩ := pairs i j
  by_cases small : w ≤ cap
  · exact ⟨w,small,l,r⟩
  have within (k : I) (h : p k w) : p k cap := by
    obtain ⟨v,hv,b⟩ := pairs k i₀
    exact convex k v cap w (limit _ b) (by omega) hv h
  exact ⟨cap,Nat.le_refl _,within i l,within j r⟩

section Penalty
open CourtAwardRange PenaltyConsistency
def decode : Nat → Option Nat
  | 0 => none
  | n+1 => some n

theorem between (span : Awards) : NatInterval (fun n => span.admits (decode n)) := by
  intro x y z xy yz l r
  cases span <;> cases x <;> cases y <;> cases z <;>
    simp [Awards.admits,decode] at * <;> omega

theorem penalty (a : I → Assessment CourtHistory Penalty.MinimumUnitReading)
    (i₀ : I) (valid : ∀ i, court.admissible (a i))
    (pairs : Pairwise (fun i => Witness court (a i))) : Together court a := by
  let p := fun i n => Witness court (a i) (decode n)
  have convex (i) : NatInterval (p i) := by
    dsimp only [p]
    simp only [← awards_exact (a i) (valid i)]
    exact between _
  have both : Pairwise p := by
    intro i j
    obtain ⟨x,l,r⟩ := pairs i j
    cases x with
    | none => exact ⟨0,l,r⟩
    | some n => exact ⟨n+1,l,r⟩
  have limit (v) (h : p i₀ v) : v ≤ (a i₀).history.accrued.amount + 1 := by
    cases v with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.succ_le_succ h.1.2.2.1
  obtain ⟨n,_,all⟩ := shared_nat_of_pairs p _ convex (clip p i₀ _ limit convex both)
  exact ⟨decode n,all⟩

end Penalty

section Filing
open SuretyConsistency

theorem filing (a : I → Assessment FilingBounds Unit) (i₀ : I)
    (pairs : Pairwise (fun i => Witness filingModel (a i))) : Together filingModel a := by
  let p := fun i => filingModel.possible (a i)
  have limit (v) (h : p i₀ v) : v ≤ (a i₀).history.collectible :=
    Nat.le_trans h.2 (Nat.min_le_left _ _)
  have convex (i) : NatInterval (p i) :=
    fun _ _ _ l r x y => ⟨Nat.le_trans x.1 l,Nat.le_trans r y.2⟩
  have both : Pairwise p := by
    intro i j
    obtain ⟨n,l,r⟩ := pairs i j
    exact ⟨n,l.1,r.1⟩
  obtain ⟨n,_,all⟩ := filing_shared_amount a _ (clip p i₀ _ limit convex both)
  exact ⟨n,all⟩

end Filing

theorem minimum (f : I → Nat) (i₀ : I) : ∃ i, ∀ j, f i ≤ f j := by
  suffices ∀ n, (∃ i, f i ≤ n) → ∃ i, ∀ j, f i ≤ f j from this _ ⟨i₀,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨i,h⟩
    exact ⟨i,fun _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ n ih =>
    rintro ⟨i,h⟩
    by_cases small : ∃ j, f j ≤ n
    · exact ih small
    · refine ⟨i,fun j => ?_⟩
      have more : ¬ f j ≤ n := fun le => small ⟨j,le⟩
      omega

section Loss
open GuaranteeLossConsistency IndependentGuarantee.BeneficiaryLiability

theorem losses (a : I → Assessment History Unit) (i₀ : I)
    (valid : ∀ i, model.admissible (a i))
    (triples : Triples (fun i => Witness model (a i))) : Together model a := by
  by_cases someProof : ∃ i s, (a i).history.established = some s
  · obtain ⟨i,s,proof⟩ := someProof
    refine ⟨s,fun j => ?_⟩
    obtain ⟨v,l,r⟩ := triples.pairs i j
    rw [l.1.2 s proof]
    exact r
  obtain ⟨i,bi⟩ := minimum (fun t => (a t).history.pockets.bank) i₀
  obtain ⟨j,pj⟩ := minimum (fun t => (a t).history.pockets.principal) i₀
  obtain ⟨k,sk⟩ := minimum (fun t => (a t).history.pockets.surety) i₀
  obtain ⟨s,x,y,z⟩ := triples i j k
  refine ⟨s,fun t => loss_witness _ (valid t) s ?_⟩
  obtain ⟨v,l,r⟩ := triples.pairs i t
  exact ⟨⟨x.1.1.1.trans (l.1.1.1.symm.trans r.1.1.1),Nat.le_trans x.1.1.2.1 (bi t),
    Nat.le_trans y.1.1.2.2.1 (pj t),Nat.le_trans z.1.1.2.2.2 (sk t)⟩,
    fun u hu => False.elim (someProof ⟨t,u,hu⟩)⟩

end Loss

section Liability
open GuaranteeResponseConsistency.Liability

theorem liability (a : I → Assessment Account Unit) (i₀ : I)
    (triples : Triples (fun i => Witness chargeModel (a i))) : Together chargeModel a := by
  have two : ∃ x y, ∀ v, Witness chargeModel (a i₀) v → v = x ∨ v = y := by
    let h := (a i₀).history
    let full := max h.interest h.sameDelayLoss + h.otherLoss
    let result := fun n => (n,n-h.credited)
    refine ⟨result (min full (h.available.getD full)),result full,?_⟩
    intro v w
    have mem := LocalVariants.variable_cases ⟨.security,21⟩ (by decide) PUnit.unit (a i₀) v w
    change v ∈ [result (min full (h.available.getD full)),result full] at mem
    simpa using mem
  obtain ⟨x,y,two⟩ := two
  by_cases hx : ∀ i, Witness chargeModel (a i) x
  · exact ⟨x,hx⟩
  obtain ⟨i,ne⟩ := Classical.not_forall.mp hx
  refine ⟨y,fun j => ?_⟩
  obtain ⟨v,w,l,r⟩ := triples i₀ i j
  rcases two v w with rfl | rfl
  · contradiction
  · exact r

end Liability
end Obligations.Audit.Repeated
