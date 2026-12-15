import Audit.RevisedAudit

namespace Obligations.Audit.GuaranteeFindings
open Consistency Composition SettlementPaths SettlementSeries RevisedBalances
open PaymentKnowledge (Archive paid later inside)
open GuaranteeResponseConsistency.Liability (Account chargeModel)
open IndependentGuarantee.GuarantorLiability (Conduct)
open RegistryEvidence (Notice slice)
open Surety (Moment)
variable {I : Type} [DecidableEq I]

structure Terms where
  interest : Nat
  sameDelayLoss : Nat
  otherLoss : Nat
  available : Option Nat
  credited : Nat

/-- Только установленные факты о единственном эпизоде по требованию.
Неустановленность и отсутствие доказательств в суде различны. -/
structure Finding (I : Type) where
  claim : I
  occurred : Moment
  intentional : Bool

variable (base : I → Terms) (docs : RegistryEvidence.File (Finding I))
  (i : I) (s t : Date)

def seen (flag : Bool) :=
  docs.any fun d => decide (d.body.claim = i ∧ d.body.intentional = flag)

def visible := slice Finding.occurred docs s.cut s.knownThrough

def clearAt := ¬ (seen (visible docs s) i true = true ∧ seen (visible docs s) i false = true)

def sound := ∀ j, clearAt docs j s

def conflict (ids : List I) := ids.filter fun j =>
  seen (visible docs s) j true && seen (visible docs s) j false

theorem conflict_iff (ids : List I) (cover : ∀ j, j ∈ ids) :
    conflict docs s ids = [] ↔ sound docs s := by
  constructor
  · intro no j h
    have m : j ∈ conflict docs s ids :=
      List.mem_filter.mpr ⟨cover j,(Bool.and_eq_true ..).mpr h⟩
    rw [no] at m
    contradiction
  intro ok
  cases h : conflict docs s ids with
  | nil => rfl
  | cons j rest =>
    have m : j ∈ conflict docs s ids := by rw [h]; exact .head _
    exact False.elim (ok j ((Bool.and_eq_true ..).mp (List.mem_filter.mp m).2))

theorem persists (le : later s t) (flag : Bool)
    (h : seen (visible docs s) i flag = true) : seen (visible docs t) i flag = true := by
  obtain ⟨d,m,e⟩ := List.any_eq_true.mp h
  obtain ⟨mem,cut,known⟩ := (RegistryEvidence.member ..).mp m
  exact List.any_eq_true.mpr ⟨d,(RegistryEvidence.member ..).mpr
    ⟨mem,DatedObservations.le_trans cut le.1,DatedObservations.le_trans known le.2⟩,e⟩

theorem prior (ok : sound docs t) (le : later s t) : sound docs s :=
  fun j both => ok j ⟨persists docs j s t le _ both.1,persists docs j s t le _ both.2⟩

def status : Conduct :=
  if seen docs i true then .intentional
  else if seen docs i false then .absenceOfIntentProved else .unresolved

theorem refinement (ok : sound docs t) (le : later s t) :
    status (visible docs s) i = .unresolved ∨
    status (visible docs s) i = status (visible docs t) i := by
  unfold status
  by_cases yes : seen (visible docs s) i true = true
  · simp [yes,persists docs i s t le true yes]
  by_cases no : seen (visible docs s) i false = true
  · have still := persists docs i s t le false no
    have absent : ¬seen (visible docs t) i true = true := fun h => ok i ⟨h,still⟩
    simp [yes,no,still,absent]
  simp [yes,no]

def account (c : Conduct) : Account :=
  ⟨(base i).interest,(base i).sameDelayLoss,(base i).otherLoss,
    (base i).available,c,(base i).credited⟩

def read (j : I) (ys : RegistryEvidence.File (Finding I)) : BasisRecord :=
  .charge (account base j (status ys j))

def basisAt := records Finding.occurred docs (read base) .bookGap

def facts : Assessment Account Unit :=
  ⟨account base i (status (visible docs s) i),s.cut,s.knownThrough,()⟩

theorem narrows (ok : sound docs t) (le : later s t) (x : Nat × Nat)
    (w : Witness chargeModel (facts base docs i t) x) :
    Witness chargeModel (facts base docs i s) x := by
  rw [← VariantEnumeration.charges_iff] at w ⊢
  simp only [facts] at w ⊢
  rcases refinement docs i s t ok le with h|h
  · rw [h]
    cases c : status (visible docs t) i <;> rw [c] at w <;>
      simp [VariantEnumeration.charge,GuaranteePaths.award,account] at w ⊢ <;>
      first | exact w | exact .inl w | exact .inr w
  rw [h]
  exact w

end Obligations.Audit.GuaranteeFindings
