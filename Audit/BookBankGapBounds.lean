import Audit.BookBankGapJoint
namespace Obligations.Audit.BookBankGap
open Consistency Composition Paragraphs RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
open Surety (Moment)

variable (c : Case)

def lo := match c.loss.established with
  | some s => s.bank
  | none => c.loss.loss - (c.loss.pockets.principal + c.loss.pockets.surety)

def hi := match c.loss.established with
  | some s => s.bank
  | none => min c.loss.loss c.loss.pockets.bank

def distribute (n : Nat) : Shares := match c.loss.established with
  | some s => s
  | none =>
    let p := min c.loss.pockets.principal (c.loss.loss - n)
    ⟨n,p,c.loss.loss - n - p⟩

theorem bounds (s : Shares) (h : GuaranteeLossConsistency.model.possible (losses c) s) :
    lo c ≤ s.bank ∧ s.bank ≤ hi c := by
  obtain ⟨ok,est⟩ := h
  change GuaranteeLossConsistency.feasible c.loss.pockets c.loss.loss s at ok
  cases eq : c.loss.established with
  | some x => simp [lo,hi,eq,est x eq]
  | none =>
    simp [GuaranteeLossConsistency.feasible,Shares.total] at ok
    simp [lo,hi,eq]
    omega

theorem realize (n : Nat) (l : lo c ≤ n) (u : n ≤ hi c) :
    GuaranteeLossConsistency.model.possible (losses c) (distribute c n) ∧
    (distribute c n).bank = n := by
  change (GuaranteeLossConsistency.feasible c.loss.pockets c.loss.loss _ ∧
    (∀ x, c.loss.established = some x → x = _)) ∧ _
  cases eq : c.loss.established with
  | some x =>
    simp [lo,hi,distribute,eq] at l u ⊢
    exact ⟨c.admissible.2 x eq,Nat.le_antisymm l u⟩
  | none =>
    simp [lo,hi,eq,distribute,GuaranteeLossConsistency.feasible,Shares.total] at l u ⊢
    omega

def full := max c.charge.interest c.charge.sameDelayLoss + c.charge.otherLoss
def cap := min (full c) (c.charge.available.getD (full c))
def gross (upper : Bool) :=
  match c.charge.conduct with
  | .absenceOfIntentProved => cap c
  | .intentional | .absenceNotProvedInCourt => full c
  | .unresolved => if upper then full c else cap c

def result (upper : Bool) := (gross c upper,gross c upper - c.charge.credited)

theorem endpoints (v : Nat × Nat) :
    chargeModel.possible (charges c) v ↔ ∃ upper, v = result c upper := by
  have two (p : Bool → Prop) : (∃ i, p i) ↔ p false ∨ p true :=
    ⟨by rintro ⟨i,h⟩; cases i; exact .inl h; exact .inr h,
      fun h => h.elim (fun v => ⟨false,v⟩) (fun v => ⟨true,v⟩)⟩
  rw [two]
  obtain ⟨x,y⟩ := v
  change ((match c.charge.conduct with
    | .absenceOfIntentProved => x = cap c
    | .intentional | .absenceNotProvedInCourt => x = full c
    | .unresolved => x = cap c ∨ x = full c) ∧ y = x - c.charge.credited) ↔ _
  cases eq : c.charge.conduct <;> simp [result,gross,eq] <;> omega

def within (delta : Int) (upper : Bool) :=
  let n := delta + (result c upper).2
  decide ((lo c : Int) ≤ n ∧ n ≤ (hi c : Int))

def passes (delta : Int) := within c delta false || within c delta true

theorem test_exact (delta : Int) (r : Profile) :
    passes c delta = true ↔ works (refs c) (plan c (some delta)) (fun b => b = input c) r := by
  rw [works_exact]
  constructor
  · intro test
    have one : ∃ u, within c delta u = true := by
      rcases Bool.or_eq_true _ _ |>.mp test with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    obtain ⟨u,h⟩ := one
    simp [within] at h
    let n := (delta + (result c u).2).toNat
    have cast : (n : Int) = delta + (result c u).2 := Int.toNat_of_nonneg (by omega)
    obtain ⟨ok,eq⟩ := realize c n (by omega) (by omega)
    refine ⟨_,_,ok,(endpoints c _).mpr ⟨u,rfl⟩,?_⟩
    intro x hit
    cases hit
    rw [eq]
    omega
  · rintro ⟨s,v,h,k,m⟩
    obtain ⟨u,rfl⟩ := (endpoints c v).mp k
    have eq := m delta rfl
    have range := bounds c s h
    have yes : within c delta u = true := by simp [within]; omega
    cases u <;> simp [passes,yes]

end Obligations.Audit.BookBankGap
