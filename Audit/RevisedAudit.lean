import Audit.RevisedEvidence

namespace Obligations.Audit.RevisedBalances
open Consistency Composition SettlementPaths SettlementSeries SettlementReview
open SettlementBook (allowed exactLedger)
open BalanceHistory (BasisWitness Transition)
open PaymentKnowledge (Archive paid extra later inside)
open Surety (Moment)
variable {I : Type} [DecidableEq I]
variable {A : Type} (event : A → Moment) (docs : RegistryEvidence.File A)
  (read : I → RegistryEvidence.File A → BasisRecord) (interpretation : Penalty.MinimumUnitReading)
variable (old : List Receipt) (xs : Archive I) (choose : Policy I)
  (a : Date) (ids : List I) (cover : ∀ i, i ∈ ids)

def admissible :=
  !a.knownThrough.before a.cut &&
    DocumentArchive.check old (PaymentKnowledge.archive xs a.knownThrough) a.cut &&
    allDates event docs a (fun ys =>
      ids.all fun i => eligible (SettlementReadings.under interpretation (read i ys)) zero)

def supported := allDates event docs a fun ys => ids.all fun i =>
  let r := SettlementReadings.under interpretation (read i ys)
  allowed r (choose i r)

theorem eligible_zero (r : BasisRecord) (s : Date) (clock : s.knownThrough.before s.cut = false) :
    eligible r zero = true ↔ Valid (basis r) s := by
  rw [← eligible_iff]
  unfold eligible
  simp only [clock,show zero.knownThrough.before zero.cut = false from rfl]

theorem admissible_iff :
    admissible event docs read interpretation old xs a ids = true ↔
      ready old xs (records event docs read interpretation) a := by
  rw [admissible,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',DocumentArchive.check_iff,
    allDates_iff]
  constructor
  · rintro ⟨⟨clock,archive⟩,test⟩
    exact ⟨clock,archive,fun i s h => (eligible_zero _ s h.2).mp
      (List.all_eq_true.mp (test s h) i (cover i))⟩
  rintro ⟨clock,archive,ok⟩
  exact ⟨⟨clock,archive⟩,fun s h => List.all_eq_true.mpr fun i _ =>
    (eligible_zero _ s h.2).mpr (ok i s h)⟩

theorem supported_iff :
    supported event docs read interpretation choose a ids = true ↔
      permitted (records event docs read interpretation) choose a := by
  rw [supported,allDates_iff]
  exact ⟨fun h i s past => List.all_eq_true.mp (h s past) i (cover i),
    fun h s past => List.all_eq_true.mpr fun i _ => h i s past⟩

inductive Verdict where
  | invalid | incompatible | realized
  deriving DecidableEq

def audit :=
  if admissible event docs read interpretation old xs a ids then
    if supported event docs read interpretation choose a ids then Verdict.realized
    else .incompatible
  else .invalid

abbrev caseModel := model old xs (records event docs read interpretation) choose

theorem audit_iff :
    let m := caseModel event docs read interpretation old xs choose
    let result := audit event docs read interpretation old xs choose a ids
    (result = .invalid ↔ ¬m.admissible a) ∧
    (result = .incompatible ↔ m.admissible a ∧ ¬ ∃ out, Witness m a out) ∧
    (result = .realized ↔ m.admissible a ∧ ∃ out, Witness m a out) := by
  dsimp only [audit]
  have adm := admissible_iff event docs read interpretation old xs a ids cover
  have sup := supported_iff event docs read interpretation choose a ids cover
  change _ ∧ _ ∧ _
  split
  · rename_i ok
    have valid : (caseModel event docs read interpretation old xs choose).admissible a := adm.mp ok
    have eq := exact old xs (records event docs read interpretation) choose a valid
    split
    · rename_i yes
      have present := eq.mpr (sup.mp yes)
      simp [valid,present,caseModel] at *
    rename_i no
    have absent := fun w => no (sup.mpr (eq.mp w))
    simp [valid,absent,caseModel] at *
    exact absent
  rename_i bad
  have invalid : ¬ (caseModel event docs read interpretation old xs choose).admissible a :=
    fun h => bad (adm.mpr h)
  simp [invalid]

end Obligations.Audit.RevisedBalances
