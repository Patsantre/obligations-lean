import Obligations.BeneficiaryLiability
import Audit.JointComposition

namespace Obligations.Audit.GuaranteeLossConsistency
open IndependentGuarantee.BeneficiaryLiability Consistency

def feasible (p : Shares) (loss : Nat) (s : Shares) : Prop :=
  s.total = loss ∧ s.bank ≤ p.bank ∧ s.principal ≤ p.principal ∧ s.surety ≤ p.surety

private def lower (p : Shares) (loss : Nat) : Shares :=
  let minimum := fun k => k - (p.total - loss)
  ⟨minimum p.bank,minimum p.principal,minimum p.surety⟩

private theorem floor_bounds (p s : Shares) (loss : Nat) (ok : feasible p loss s) :
    (lower p loss).bank ≤ s.bank ∧ (lower p loss).principal ≤ s.principal ∧
    (lower p loss).surety ≤ s.surety := by
  simp only [feasible,Shares.total] at ok
  simp only [lower,Shares.total]
  omega

private theorem attained (p : Shares) (loss : Nat) (bound : loss ≤ p.total) :
    (∃ s, feasible p loss s ∧ s.bank = (lower p loss).bank) ∧
    (∃ s, feasible p loss s ∧ s.principal = (lower p loss).principal) ∧
    (∃ s, feasible p loss s ∧ s.surety = (lower p loss).surety) := by
  obtain ⟨a,b,c⟩ := p
  simp only [Shares.total] at bound
  simp only [lower,feasible,Shares.total]
  let x := a-(a+b+c-loss)
  let y := b-(a+b+c-loss)
  let z := c-(a+b+c-loss)
  refine ⟨⟨⟨x,min b (loss-x),loss-x-min b (loss-x)⟩,?_,rfl⟩,
    ⟨⟨min a (loss-y),y,loss-y-min a (loss-y)⟩,?_,rfl⟩,
    ⟨⟨min a (loss-z),loss-z-min a (loss-z),z⟩,?_,rfl⟩⟩ <;>
    dsimp [x,y,z] <;> omega

theorem allocation_proved (p s : Shares) (loss : Nat) :
    allocate p loss (some s) = .ok s ↔ feasible p loss s := by
  unfold allocate
  simp [feasible,Shares.total,Option.orElse,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw]
  split <;> (try split) <;> simp_all <;> omega

private theorem same_lower (p s : Shares) (loss : Nat) (unique : ∀ v, feasible p loss v → v = s)
    (bound : loss ≤ p.total) : lower p loss = s := by
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,⟨c,hc,ec⟩⟩ := attained p loss bound
  rw [unique _ ha] at ea
  rw [unique _ hb] at eb
  rw [unique _ hc] at ec
  cases s
  generalize eq : lower p loss = l at *
  cases l
  simp_all

theorem allocation_inferred (p s : Shares) (loss : Nat) :
    allocate p loss none = .ok s ↔ feasible p loss s ∧ ∀ v, feasible p loss v → v = s := by
  by_cases bound : loss ≤ p.total
  · have fits : (lower p loss).bank ≤ p.bank ∧ (lower p loss).principal ≤ p.principal ∧
        (lower p loss).surety ≤ p.surety := by simp only [lower]; omega
    by_cases exactSum : (lower p loss).total = loss
    · have good : feasible p loss (lower p loss) := ⟨exactSum,fits⟩
      have unique (v : Shares) (hv : feasible p loss v) : v = lower p loss := by
        have floors := floor_bounds p v loss hv
        obtain ⟨a,b,c⟩ := v
        generalize eq : lower p loss = l at *
        cases l
        simp only [feasible,Shares.total] at hv exactSum
        simp_all only [Shares.mk.injEq]
        omega
      have run : allocate p loss none = .ok (lower p loss) := by
        unfold allocate
        simp only [lower] at exactSum fits ⊢
        simp [Nat.not_lt.mpr bound,exactSum,Option.orElse, fits.1,fits.2.1,fits.2.2,
          Nat.not_lt.mpr fits.1,Nat.not_lt.mpr fits.2.1,Nat.not_lt.mpr fits.2.2,
          pure,Except.pure,bind,Except.bind]
      rw [run,Except.ok.injEq]
      exact ⟨fun eq => eq ▸ ⟨good,unique⟩, fun h => (unique _ h.1).symm⟩
    · have fail : allocate p loss none = .error .attribution := by
        unfold allocate
        simp only [lower] at exactSum
        simp [Nat.not_lt.mpr bound,exactSum,Option.orElse,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw]
        rfl
      rw [fail]
      constructor
      · intro bad; contradiction
      · intro ⟨hs,unique⟩
        exact (exactSum ((congrArg Shares.total (same_lower _ _ _ unique bound)).trans hs.1)).elim
  · have fail : allocate p loss none = .error .causalAmount := by
      simp [allocate,Nat.lt_of_not_ge bound,throw,MonadExceptOf.throw]
      rfl
    rw [fail]
    constructor
    · intro bad; contradiction
    · intro ⟨hs,_⟩
      simp only [feasible,Shares.total] at hs
      simp only [Shares.total] at bound
      omega

structure History where
  pockets : Shares
  loss : Nat
  established : Option Shares

inductive Conclusion where
  | recorded (s : Shares)
  | uniquelyDetermined (s : Shares)
  | bankFloor (n : Nat)

def model : Model History Unit Unit Unit Conclusion Shares where
  admissible a := let h := a.history
    h.loss ≤ h.pockets.total ∧ ∀ s, h.established = some s → feasible h.pockets h.loss s
  possible a s := feasible a.history.pockets a.history.loss s ∧
    ∀ v, a.history.established = some v → v = s
  derives a _ _ result := let h := a.history
    match result with
    | .recorded s => allocate h.pockets h.loss h.established = .ok s
    | .uniquelyDetermined s => allocate h.pockets h.loss none = .ok s
    | .bankFloor n => n ≤ (lower h.pockets h.loss).bank
  satisfies o _ result := match result with
    | .recorded s | .uniquelyDetermined s => o = s
    | .bankFloor n => n ≤ o.bank
  gap a _ := a.history.established = none ∧ ∃ x y, feasible a.history.pockets a.history.loss x ∧
    feasible a.history.pockets a.history.loss y ∧ x ≠ y

theorem loss_witness (a : Assessment History Unit) (valid : model.admissible a)
    (s : Shares) (possible : model.possible a s) : Composition.Witness model a s := by
  let h := a.history
  obtain ⟨hs,est⟩ := possible
  have evidence := valid.2
  refine ⟨⟨hs,est⟩,?_⟩
  intro _ _ f rule
  cases f with
  | bankFloor n => exact Nat.le_trans rule (floor_bounds _ _ _ hs).1
  | uniquelyDetermined v => exact ((allocation_inferred _ _ _).mp rule).2 _ hs
  | recorded v =>
    change allocate h.pockets h.loss h.established = .ok v at rule
    cases p : h.established with
    | none =>
      rw [p] at rule
      exact ((allocation_inferred _ _ _).mp rule).2 _ hs
    | some x =>
      have posted := (allocation_proved _ _ _).mpr (evidence x p)
      rw [p,posted] at rule
      exact (est x p).symm.trans (Except.ok.inj rule)

theorem loss_realizable : JointlyRealizable model := by
  intro a ⟨bound,evidence⟩
  let h := a.history
  have existsOutcome : ∃ s, feasible h.pockets h.loss s ∧ ∀ v, h.established = some v → v = s := by
    cases proof : h.established with
    | none =>
      obtain ⟨s,hs,_⟩ := (attained _ _ bound).1
      exact ⟨s,hs,by simp [proof]⟩
    | some s => exact ⟨s,evidence s proof,by simp [proof]⟩
  obtain ⟨s,hs,est⟩ := existsOutcome
  exact ⟨s,loss_witness a ⟨bound,evidence⟩ s ⟨hs,est⟩⟩

theorem loss_compatible : Compatible model := joint_implies_compatible _ loss_realizable

end Obligations.Audit.GuaranteeLossConsistency
