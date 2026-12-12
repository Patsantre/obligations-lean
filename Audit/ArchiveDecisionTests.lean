import Audit.ArchiveDecision

namespace Obligations.Audit.ArchiveDecisionTests
open ArchiveCalendar ArchiveInputs ArchiveDecision CourtAwardParagraphs CourtArchiveRealization
open CourtAwardHistory.Examples Damages

abbrev Dossier := Source String String
def ordinary : Dossier := ⟨hearing,terms,(afterDecision 16 16).ledger.file⟩
def early : Observation := ⟨⟨2,0⟩,⟨2,0⟩,20⟩
def later : Observation := ⟨⟨4,0⟩,⟨4,0⟩,16⟩
def dates (late : Bool) := if late then later else early

def capped (consumer : Bool) : Dossier :=
  let proven := fun b => ClaimTransfer.Statutory.Evidence.decided b ⟨0,0⟩
  let statute : StatutoryMeasure String := ⟨"мера",false,some 3⟩
  let clause : CapClause String := ⟨"оговорка",⟨0,0⟩,2,proven false,proven consumer,proven false,proven false,none⟩
  {ordinary with file := {ordinary.file with limitTerms := some ⟨ordinary.file.ref,some statute,some clause⟩}}

def tiny (r : Penalty.MinimumUnitReading) : Dossier :=
  let a := hearing.assessment
  let h := {hearing with assessment := {a with reading := r,history :=
    {a.history with accrued := ⟨.contract,1⟩,floor := 0}}}
  let t := {terms with clause := {terms.clause with tariff := PenaltyConsistency.fixed 1},agreed := 1,fixedClause := rfl}
  ⟨h,t,beforeDecision.ledger.file⟩

theorem data :
    current ordinary early = some (.interval 12 39) ∧
    current ordinary later = some (.interval 16 16) ∧
    current (tiny .bookGap) early = some .openMinimum ∧
    current (tiny .keepMinimum) early = some (.interval 1 1) ∧
    current {ordinary with file := (afterDecision 41 37).ledger.file} later = none ∧
    current {ordinary with file := beforeDecision.ledger.file} later = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gaps :
    AtDate (tiny .bookGap) early (history (tiny .bookGap)) ∧
    (history (tiny .bookGap)).balances early.cut early.known = none ∧
    AtDate (tiny .keepMinimum) early (history (tiny .keepMinimum)) ∧
    (history (tiny .keepMinimum)).balances early.cut early.known = some (1,19) :=
  ⟨all_dates _ _ rfl,rfl,all_dates _ _ rfl,rfl⟩

def Supported (s : Dossier) (x y : Nat × Nat) :=
  ∃ o, Calendar s dates o ∧ o.choice = some 16 ∧
    o.balances early.cut early.known = some x ∧ o.balances later.cut later.known = some y

theorem fixed (s : Dossier) (valid : ∀ t, check s (dates t) = true)
    (visible : ∃ r, (later.fromFile s.file).file.penalty = some r)
    (choice : selected s = some 16) (x y : Nat × Nat) :
    Supported s x y ↔
      (history s).balances early.cut early.known = some x ∧
      (history s).balances later.cut later.known = some y := by
  constructor
  · rintro ⟨o,w,_,l,r⟩
    obtain ⟨doc,h⟩ := visible
    have same := (ArchiveDecision.unique s dates valid o w true doc h).2
    exact ⟨(same false).symm.trans l,(same true).symm.trans r⟩
  · exact fun h => ⟨_,realize _ _ valid,choice,h⟩

theorem all_cases (x y : Nat × Nat) :
    (Supported ordinary x y ↔ x = (16,4) ∧ y = (16,0)) ∧
    (Supported (capped false) x y ↔ x = (16,2) ∧ y = (14,0)) ∧
    (Supported (capped true) x y ↔ x = (16,3) ∧ y = (15,0)) := by
  rw [fixed ordinary (by intro t; cases t <;> rfl) ⟨_,rfl⟩ rfl,
      fixed (capped false) (by intro t; cases t <;> rfl) ⟨_,rfl⟩ rfl,
      fixed (capped true) (by intro t; cases t <;> rfl) ⟨_,rfl⟩ rfl]
  change (some (16,4) = some x ∧ some (16,0) = some y ↔ _) ∧
    (some (16,2) = some x ∧ some (14,0) = some y ↔ _) ∧
    (some (16,3) = some x ∧ some (15,0) = some y ↔ _)
  simp [eq_comm]

end Obligations.Audit.ArchiveDecisionTests
