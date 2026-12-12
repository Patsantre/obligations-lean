import Audit.ArchiveInputs

namespace Obligations.Audit.ArchiveDecision
open ArchiveCalendar ArchiveInputs CourtArchiveRealization CourtAwardParagraphs CourtAwardRange
open CourtAwardCandidates (inside inside_exact)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P)

def initial : Awards → Option Nat
  | .openMinimum => none
  | .interval l _ => some l

theorem initial_ok : (courtRange s.hearing).admits (initial (courtRange s.hearing)) := by
  unfold courtRange awards
  split
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · split
    · cases s.hearing.assessment.reading <;> simp [initial,Awards.admits]
    · simp [initial,Awards.admits]; omega

/-- Ретроспективный свидетель для всего архива. Нижняя граница даёт
один допустимый пример, когда решение суда не установлено. -/
def selected : Option Nat :=
  let r := courtRange s.hearing
  match s.file.penalty with
  | none => initial r
  | some doc => if inside r doc.decision.awarded then some doc.decision.awarded else initial r

theorem allowed : (courtRange s.hearing).admits (selected s) := by
  unfold selected
  dsimp only
  split
  · exact initial_ok s
  · split
    · exact (inside_exact ..).mp (by assumption)
    · exact initial_ok s

def history := canonical s (selected s)

variable (d : Observation)

theorem binding (ok : Valid s d) (r : Damages.PenaltyAward K P)
    (seen : (d.fromFile s.file).file.penalty = some r) :
    selected s = some r.decision.awarded := by
  have original : s.file.penalty = some r := by
    cases e : s.file.penalty with
    | none => simp [Observation.fromFile,e,Option.filter] at seen
    | some doc =>
      simp [Observation.fromFile,e,Option.filter] at seen
      exact congrArg some seen.2
  obtain ⟨o,w⟩ := jointly_realizable _ _ _ _ ok
  have eq := (w.2 d (.head _)).2.2.1 r seen
  have yes := w.1
  rw [eq] at yes
  simp only [selected,original,(inside_exact ..).mpr yes,if_true]

theorem all_dates (ok : check s d = true) : AtDate s d (history s) := by
  have v := (check_iff ..).mp ok
  exact (single s d v _).mpr ⟨allowed s,binding s d v⟩

theorem realize {T : Type} (dates : T → Observation)
    (ok : ∀ t, check s (dates t) = true) : Calendar s dates (history s) :=
  ⟨allowed s,fun t => all_dates s _ (ok t)⟩

/-- На срезе используются только видимые сведения. -/
def current : Option Awards :=
  if check s d then
    match (d.fromFile s.file).file.penalty with
    | none => some (courtRange s.hearing)
    | some r => some (.interval r.decision.awarded r.decision.awarded)
  else none

theorem current_iff (n : Option Nat) :
    (∃ r, current s d = some r ∧ r.admits n) ↔
      Valid s d ∧ ∃ o, AtDate s d o ∧ o.choice = n := by
  by_cases ok : check s d = true
  · have v := (check_iff ..).mp ok
    rw [show (Valid s d ∧ ∃ o, AtDate s d o ∧ o.choice = n) ↔
        AtDate s d (canonical s n) from by
          constructor
          · rintro ⟨_,o,w,rfl⟩
            exact normalize _ _ v _ w
          · exact fun h => ⟨v,_,h,rfl⟩,single s d v]
    cases e : (d.fromFile s.file).file.penalty with
    | none => simp [current,ok,e]
    | some r =>
      have valid := allowed s
      rw [binding s d v r e] at valid
      cases n with
      | none => simp [current,ok,e,Awards.admits]
      | some x =>
        simp only [current,ok,e,if_true,Option.some.injEq,exists_eq_right]
        constructor
        · rintro ⟨_,rfl,h⟩
          have eq := Nat.le_antisymm h.2 h.1
          subst x
          exact ⟨valid,fun _ z => by cases z; rfl⟩
        · rintro ⟨_,h⟩
          rw [h r rfl]
          exact ⟨_,rfl,Nat.le_refl _,Nat.le_refl _⟩
  · simp [current,ok,← check_iff]

theorem unique {T : Type} (dates : T → Observation)
    (ok : ∀ t, check s (dates t) = true) (o : Outcome) (w : Calendar s dates o)
    (t : T) (r : Damages.PenaltyAward K P)
    (seen : ((dates t).fromFile s.file).file.penalty = some r) :
    o.choice = (history s).choice ∧ ∀ u,
      o.balances (dates u).cut (dates u).known =
        (history s).balances (dates u).cut (dates u).known := by
  have v := fun i => (check_iff ..).mp (ok i)
  have e := ((w.2 t).2 _ (.head _)).2.2.1 r seen
  have eq := e.trans (binding s _ (v t) _ seen).symm
  refine ⟨eq,fun u => ?_⟩
  rw [determined s _ (v u) _ (w.2 u),eq]
  rfl

theorem hidden (r : Damages.PenaltyAward K P) (late : d.known.before r.known = true) :
    current {s with file := {s.file with penalty := some r}} d =
      current {s with file := {s.file with penalty := none}} d := by
  simp [current,check,Observation.fromFile,Option.filter,late]

end Obligations.Audit.ArchiveDecision
