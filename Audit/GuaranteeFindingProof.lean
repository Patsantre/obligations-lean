import Audit.GuaranteeFindings

namespace Obligations.Audit.GuaranteeFindings
open Consistency Composition SettlementPaths SettlementSeries RevisedBalances
open PaymentKnowledge (Archive paid later inside)
open GuaranteeResponseConsistency.Liability (Account chargeModel)
open IndependentGuarantee.GuarantorLiability (Conduct)
open RegistryEvidence (Notice slice)
open Surety (Moment)
variable {I : Type} [DecidableEq I]
variable (base : I → Terms) (docs : RegistryEvidence.File (Finding I))
  (i : I) (s t : Date)

theorem allowed_iff (n : Option Nat) :
    SettlementBook.allowed (basisAt base docs i s) n = true ↔
      ∃ x, Witness chargeModel (facts base docs i s) x ∧ some x.2 = n := by
  let h := (facts base docs i s).history
  cases n with
  | none =>
    constructor
    · intro bad; contradiction
    rintro ⟨_,_,bad⟩
    contradiction
  | some n =>
    change SettlementReview.fits (.charge h) n = true ↔ _
    simp only [SettlementReview.fits,decide_eq_true_eq,← VariantEnumeration.charges_iff,
      List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq]
    constructor
    · rintro (e|e)
      · exact ⟨_,Or.inl rfl,e⟩
      exact ⟨_,Or.inr rfl,e⟩
    rintro ⟨x,hx,e⟩
    rcases hx with rfl|rfl
    · exact .inl e
    exact .inr e

variable (old : List Receipt) (xs : Archive I) (choose : Policy I) (a : Date)
  (ids : List I) (cover : ∀ j, j ∈ ids)

def model :=
  let m := RevisedBalances.model old xs (basisAt base docs) choose
  {m with admissible := fun u => sound docs u ∧ m.admissible u}

theorem joint (high : I → Bool) :
    JointlyRealizable (model base docs old xs (fun j => endpoint (high j))) :=
  fun u ok => RevisedBalances.joint old xs (basisAt base docs) high u ok.2

/-- Ретроспективный вопрос: есть ли одна исходная сумма на всех срезах?
Самая поздняя пара дат входит в проверку. -/
theorem constant_iff (n : I → Option Nat)
    (ok : (model base docs old xs (fun j _ => n j)).admissible a) :
    (∃ out, Witness (model base docs old xs (fun j _ => n j)) a out) ↔
    ∀ j, SettlementBook.allowed (basisAt base docs j a) (n j) = true := by
  rw [show (∃ out, Witness (model base docs old xs (fun j _ => n j)) a out) ↔
      permitted (basisAt base docs) (fun j _ => n j) a from
        RevisedBalances.exact old xs _ _ a ok.2]
  constructor
  · intro test j
    exact test j a (PaymentKnowledge.self a ok.2.1)
  intro final j u past
  obtain ⟨x,w,e⟩ := (allowed_iff base docs j a _).mp (final j)
  exact (allowed_iff base docs j u _).mpr ⟨x,narrows base docs j u a ok.1 past.1 x w,e⟩

def assess :=
  if (conflict docs a ids).isEmpty then
    audit Finding.occurred docs (read base) .bookGap old xs choose a ids
  else Verdict.invalid

theorem assess_iff :
    let m := model base docs old xs choose
    let result := assess base docs old xs choose a ids
    (result = .invalid ↔ ¬m.admissible a) ∧
    (result = .incompatible ↔ m.admissible a ∧ ¬ ∃ out, Witness m a out) ∧
    (result = .realized ↔ m.admissible a ∧ ∃ out, Witness m a out) := by
  have eq : (conflict docs a ids).isEmpty = true ↔ sound docs a := by
    rw [← conflict_iff docs a ids cover]
    cases conflict docs a ids <;> simp [List.isEmpty]
  dsimp only [assess]
  split
  · rename_i h
    simp only [model,(eq.mp h),true_and]
    exact audit_iff Finding.occurred docs (read base) .bookGap old xs choose a ids cover
  rename_i h
  have no : ¬sound docs a := fun yes => h (eq.mpr yes)
  simp [model,no]

end Obligations.Audit.GuaranteeFindings
