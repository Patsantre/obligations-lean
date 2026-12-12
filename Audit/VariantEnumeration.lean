import Audit.RegistryModel
import Audit.ResidualSearch

namespace Obligations.Audit.VariantEnumeration
open Consistency Composition Paragraphs LocalVariants RegistryPaths
open CourtAwardCandidates CourtAwardRange
open IndependentGuarantee.BeneficiaryLiability

def interval (lo hi : Nat) := amounts (.interval lo hi)

theorem interval_iff (lo hi n : Nat) :
    n ∈ interval lo hi ↔ lo ≤ n ∧ n ≤ hi := amounts_exact _ _

section Filing
open SuretyConsistency

def filings (h : FilingBounds) :=
  interval (min h.collectible h.lower) (min h.collectible (h.upper+h.concurrent))

theorem filings_iff (a : Assessment FilingBounds Unit) (n : Nat) :
    n ∈ filings a.history ↔ Witness filingModel a n := by
  rw [filings,interval_iff]
  refine ⟨fun valid => ⟨valid,?_⟩,And.left⟩
  intro _ _ f rule
  cases f with
  | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ valid
  | atLeast k => exact Nat.le_trans rule valid.1
  | atMost k => exact Nat.le_trans valid.2 rule
  | unresolved => trivial

end Filing

section Loss
open GuaranteeLossConsistency

/-- Перечисляются только достижимые доли. Остаток после первых двух
полностью определяет долю поручителя. -/
def splits (p : Shares) (loss : Nat) :=
  (interval (loss - (p.principal + p.surety)) (min loss p.bank)).bind fun x =>
    (interval (loss - x - p.surety) (min (loss - x) p.principal)).map fun y =>
      Shares.mk x y (loss - x - y)

theorem splits_iff (p s : Shares) (loss : Nat) :
    s ∈ splits p loss ↔ feasible p loss s := by
  obtain ⟨a,b,c⟩ := s
  simp only [splits,member_bind,List.mem_map,interval_iff,Shares.mk.injEq,feasible,Shares.total]
  constructor
  · rintro ⟨x,h,y,g,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨a,by omega,b,by omega,rfl,rfl,by omega⟩

def distributions (h : History) :=
  match h.established with
  | some s => [s]
  | none => splits h.pockets h.loss

theorem distributions_iff (a : Assessment History Unit) (valid : model.admissible a) (s : Shares) :
    s ∈ distributions a.history ↔ Witness model a s := by
  have eq : Witness model a s ↔ model.possible a s := ⟨And.left,loss_witness _ valid _⟩
  rw [eq]
  change _ ↔ feasible _ _ _ ∧ ∀ v, a.history.established = some v → v = s
  cases e : a.history.established with
  | none => simp [distributions,e,splits_iff]
  | some v =>
    simp [distributions,e]
    exact ⟨fun h => ⟨h.symm ▸ valid.2 v e,h.symm⟩,fun h => h.2.symm⟩

end Loss

section Liability
open GuaranteeResponseConsistency.Liability

def charge (h : Account) (b : Bool) :=
  let n := GuaranteePaths.award ⟨h,0,0⟩ b
  (n,n-h.credited)

theorem charges_iff (a : Assessment Account Unit) (x : Nat × Nat) :
    x ∈ [charge a.history false,charge a.history true] ↔ Witness chargeModel a x := by
  obtain ⟨n,k⟩ := x
  rw [GuaranteeVariants.charge_iff]
  let d : GuaranteePaths.File := ⟨a.history,0,0⟩
  change _ ↔ (match a.history.conduct with
    | .absenceOfIntentProved => n = GuaranteePaths.capped d
    | .intentional | .absenceNotProvedInCourt => n = GuaranteePaths.full d
    | .unresolved => n = GuaranteePaths.capped d ∨ n = GuaranteePaths.full d) ∧ k = n - a.history.credited
  cases e : a.history.conduct <;> simp [charge,GuaranteePaths.award,d,e] <;> omega

end Liability

structure Solver (p : Paragraph) where
  run : ∀ args, Assessment (instanceAt p args).History (instanceAt p args).Reading →
    List (instanceAt p args).Outcome
  exact : ∀ args a, (instanceAt p args).model.admissible a → ∀ x,
    x ∈ run args a ↔ Witness (instanceAt p args).model a x
  binary : narrow p = true → ∀ args a, (run args a).length = 2

def solver : (p : Paragraph) → Option (Solver p)
  | ⟨.security,⟨4,_⟩⟩ => some {
      run := fun _ a => ResidualSearch.options
        (awards a.history.accrued.amount a.history.floor a.reading)
      exact := fun _ a valid x => (ResidualSearch.options_iff ..).trans (awards_exact a valid x)
      binary := by intro h; contradiction }
  | ⟨.security,⟨11,_⟩⟩ => some {
      run := fun _ a => filings a.history
      exact := fun _ a _ => filings_iff a
      binary := by intro h; contradiction }
  | ⟨.security,⟨19,_⟩⟩ => some {
      run := fun _ a => distributions a.history
      exact := fun _ => distributions_iff
      binary := by intro h; contradiction }
  | ⟨.security,⟨21,_⟩⟩ => some {
      run := fun _ a => [charge a.history false,charge a.history true]
      exact := fun _ a _ => charges_iff a
      binary := fun _ _ _ => rfl }
  | _ => none

theorem coverage : ParagraphReview.paragraphs.all
    (fun p => (solver p).isSome == !fixed p) = true := rfl

theorem fixed_iff (p : Paragraph) : solver p = none ↔ fixed p = true := by
  have check := List.all_eq_true.mp coverage p (ParagraphReview.covers p)
  cases hs : solver p <;> cases f : fixed p <;> simp_all

end Obligations.Audit.VariantEnumeration
