import Audit.AllocationEpisodes

namespace Obligations.Audit.AllocationEpisodeTests
open AllocationEpisodes CourtAwardHistory CourtAwardHistory.Examples CourtOffsetConsistency

def first : Episode String String := ⟨hearing,terms,[beforeDecision,afterDecision 16 16]⟩
def secondRef := {hearing.ref with episode := "замена", duty := "оборудование"}

def second (amount floor : Nat) (r : Penalty.MinimumUnitReading) : Episode String String :=
  let a := hearing.assessment
  let h := {hearing with ref := secondRef, assessment :=
    {a with history := {a.history with accrued := ⟨.contract,amount⟩,floor := floor},reading := r}}
  let i := {terms.incident with debtId := secondRef.duty}
  let c := {terms.clause with debtId := secondRef.duty,tariff := PenaltyConsistency.fixed amount}
  let law : TariffFile String String := ⟨⟨i,c,amount,0,false,false,by rfl⟩,secondRef,"рубль"⟩
  let l := beforeDecision.ledger
  let cut := {beforeDecision with ledger := {l with file := {l.file with ref := secondRef},sanction := amount}}
  ⟨h,law,[cut]⟩

def ids := [hearing.ref.episode,secondRef.episode]
def book (k : String) := if k = hearing.ref.episode then first else second 40 12 .bookGap
def review (total : Nat) := audit ids book total "рубль" .bookGap

theorem prepared : Ready ids book "рубль" .bookGap := (checked_iff ..).mp (by rfl)

theorem boundaries (total : Nat) :
    (∃ x, review total = .assigned x) ↔ 28 ≤ total ∧ total ≤ 36 := by
  unfold review
  rw [assigned_iff,← exact ids book total prepared]
  have low : ReturnCapacity.sum (bounds book).low ids = 28 := by rfl
  have high : ReturnCapacity.sum (bounds book).high ids = 36 := by rfl
  unfold AllocationSearch.room
  rw [low,high,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => h.2.2,fun h => ⟨prepared,by rfl,h⟩⟩

theorem observed :
    review 27 = .conflict ∧ review 37 = .conflict ∧
    review 31 = .assigned (AllocationSearch.choose ids 31 (bounds book)) ∧
    (ids.map (AllocationSearch.choose ids 31 (bounds book))) = [16,15] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem actual : Joint ids book 31 (AllocationSearch.choose ids 31 (bounds book)) :=
  (assigned ids book 31 "рубль" .bookGap _ observed.2.2.1).2.2

def single (r : Penalty.MinimumUnitReading) :=
  audit [secondRef.episode] (fun _ => second 1 0 r) 1 "рубль" r

theorem cases_checked :
    single .bookGap = .unresolved [secondRef.episode] ∧
    (∃ x, single .keepMinimum = .assigned x) ∧
    audit ids book 31 "доллар" .bookGap = .invalid ∧
    audit ids book 31 "рубль" .keepMinimum = .invalid ∧
    audit (ids ++ ids) book 62 "рубль" .bookGap = .invalid ∧
    audit ids (fun _ => first) 32 "рубль" .bookGap = .invalid :=
  ⟨rfl,⟨_,rfl⟩,rfl,rfl,rfl,rfl⟩

def conflict : Episode String String := {first with cuts := [beforeDecision,afterDecision 30 26]}
def missing : Episode String String := {first with cuts := []}

theorem distinct_reasons :
    audit [hearing.ref.episode] (fun _ => conflict) 30 "рубль" .bookGap = .conflict ∧
    audit [hearing.ref.episode] (fun _ => missing) 30 "рубль" .bookGap = .invalid ∧
    audit [secondRef.episode] (fun _ => second 1 0 .bookGap) 0 "рубль" .bookGap =
      .unresolved [secondRef.episode] :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.AllocationEpisodeTests
