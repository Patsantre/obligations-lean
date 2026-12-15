import Audit.HeldPosting
import Audit.AssignedPosting

namespace Obligations.Audit.AssignedExecution
open Consistency AssignedSetoff AssignedBar
open Composition (Witness)
open Discharge (Book Duty)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : Input P I) (o : Result P)

def book (d : Duty String P) :=
  {a.history.other with duties := d :: a.history.other.duties}

def restored (d : Duty String P) :=
  ∃ grant, a.history.price.snapshot a.cut = .ok (grant,d)

def frame (d : Duty String P) :=
  o.ledger.asOf = a.knownThrough ∧
  o.ledger.book = {(book a d).throughDate a.knownThrough with records := o.ledger.book.records}

def narrowed (n m : Setoff.Notice P) :=
  ∃ x y, m = limited n x y ∨ m = limited {n with activeEarlyByLaw := none} x y

def sent (d : Duty String P) (m : Setoff.Notice P) : HeldPosting.Input P :=
  ⟨(book a d,[m]),a.cut,a.knownThrough,()⟩

def skipped (d : Duty String P) : HeldPosting.Input P :=
  ⟨(Setoff.sourceBook (book a d) [a.history.notice.id],[]),a.cut,a.knownThrough,()⟩

def posted (d : Duty String P) :=
  a.history.notice.recipient = o.holder ∧ ∃ m,
    narrowed a.history.notice m ∧
    HeldPosting.calculate (some o.holder) (sent a d m) = .ok o.ledger ∧
    Witness (HeldPosting.model (some o.holder)) (sent a d m) o.ledger

def idle (d : Duty String P) :=
  o.ledger.entries = [] ∧
  HeldPosting.calculate none (skipped a d) = .ok o.ledger ∧
  Witness (SetoffPostingConsistency.model P) (skipped a d) o.ledger

def shared :=
  Witness (AssignedBar.model P I) a o ∧
  ∃ d, restored a d ∧ frame a o d ∧ (idle a o d ∨ posted a o d)

theorem restore (date : delivered a) (run : produced a o) :
    ∃ d, restored a d ∧ Execution (book a d) a.history.notice o.holder a.knownThrough o.ledger := by
  obtain ⟨_,cert⟩ := assessed_execution a.history.price a.history.other a.history.basis a.history.notice
    a.reading.1 a.history.awareness a.reading.2 o run
  obtain ⟨g,d,snap,ledger⟩ := (cert a.cut date.1).2
  rw [date.2]
  exact ⟨d,⟨g,snap⟩,ledger⟩

theorem exact (date : delivered a) : shared a o ↔ produced a o := by
  constructor
  · exact fun h => (AssignedBar.witness a o date).mp h.1
  intro run
  obtain ⟨d,snap,exec⟩ := restore a o date run
  refine ⟨(AssignedBar.witness a o date).mpr run,d,snap,?_⟩
  rcases exec with none | ⟨address,x,y,hit⟩
  · have ok : HeldPosting.calculate Option.none (skipped a d) = .ok o.ledger := none
    have facts := (HeldPosting.frame _ _ _ ok).2
    have empty := Setoff.withoutNotice (Setoff.sourceBook (book a d) [a.history.notice.id]) a.knownThrough
    rw [none] at empty
    exact ⟨facts,Or.inl ⟨Except.ok.inj empty,ok,HeldPosting.witness _ _ _ ok⟩⟩
  · have finish (m : Setoff.Notice P) (same : narrowed a.history.notice m)
        (hit : Setoff.postAssigned (book a d) m o.holder a.knownThrough = .ok o.ledger) :
        frame a o d ∧ (idle a o d ∨ posted a o d) := by
      have ok : HeldPosting.calculate (some o.holder) (sent a d m) = .ok o.ledger := hit
      exact ⟨(HeldPosting.frame _ _ _ ok).2,
        Or.inr ⟨address,m,same,ok,HeldPosting.witness _ _ _ ok⟩⟩
    rcases hit with one | two
    · exact finish _ ⟨x,y,Or.inl rfl⟩ one
    · exact finish _ ⟨x,y,Or.inr rfl⟩ two

theorem joint (valid : domain a) : ∃ o, shared a o := by
  obtain ⟨date,r,run⟩ := valid
  exact ⟨r,(exact a r date).mpr run⟩

theorem unique (date : delivered a) (x y : Result P) (one : shared a x) (two : shared a y) :
    x = y := AssignedBar.unique a date x y one.1 two.1

theorem positive (valid : shared a o) (used : 0 < o.applied) :
    ∃ d, restored a d ∧ frame a o d ∧ posted a o d := by
  obtain ⟨_,d,snap,fr,kind⟩ := valid
  rcases kind with idle | actual
  · simp [Result.applied,Setoff.Result.applied,idle.1] at used
  · exact ⟨d,snap,fr,actual⟩

theorem same_notice (n m : Setoff.Notice P) (selection : narrowed n m) :
    m.id = n.id ∧ m.recipient = n.recipient ∧ m.declarant = n.declarant ∧
    m.delivered = n.delivered ∧ m.active.target = n.active.target ∧
    m.passive.target = n.passive.target ∧ m.limit = n.limit := by
  obtain ⟨_,_,rfl | rfl⟩ := selection <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem different_address (n : Setoff.Notice P) (cut : Surety.Moment)
    (diff : n.recipient ≠ n.passive.target.creditor) : n.permitted cut = some false := by
  let parties := n.declarant == n.active.target.creditor && n.active.target.debtor == n.passive.target.creditor &&
    n.declarant == n.passive.target.debtor && n.recipient == n.passive.target.creditor &&
    n.declarant != n.recipient
  have denied (rest : List (Option Bool)) : Delay.together (some parties :: rest) = some false := by
    simp [parties,diff,Delay.together]
  apply denied

theorem ordinary_iff_zero (date : delivered a) (run : produced a o)
    (b : Book String P) (same : b.records = a.history.other.records)
    (diff : a.history.notice.recipient ≠ a.history.notice.passive.target.creditor) :
    AssignedPosting.Combined a b ↔ o.applied = 0 := by
  have original := (assessed_on a.history.price a.history.other a.history.basis a.history.notice
    a.reading.1 a.history.awareness a.reading.2 o run)
  obtain ⟨_,_,_,_,notice,_⟩ := original
  unfold Result.applied
  rw [notice,← AssignedPosting.refused_iff a o b run same (different_address _ _ diff)]
  have w := (AssignedBar.witness a o date).mpr run
  constructor
  · rintro ⟨x,one,two⟩
    have eq := AssignedBar.unique a date x o one w
    subst x
    exact two
  · exact fun both => ⟨o,w,both⟩

theorem positive_conflict (date : delivered a) (valid : shared a o) (used : 0 < o.applied)
    (diff : o.holder ≠ a.history.notice.passive.target.creditor)
    (b : Book String P) (same : b.records = a.history.other.records) :
    ¬ AssignedPosting.Combined a b := by
  obtain ⟨_,_,_,address,_⟩ := positive a o valid used
  rw [ordinary_iff_zero a o date ((exact a o date).mp valid) b same (by rw [address]; exact diff)]
  exact Nat.ne_of_gt used

theorem same_duty {d e : Duty String P} (first : restored a d) (second : restored a e) :
    d = e := by
  obtain ⟨_,one⟩ := first
  obtain ⟨_,two⟩ := second
  exact congrArg Prod.snd (Except.ok.inj (one.symm.trans two))

theorem preserved (valid : shared a o) (d : Duty String P) (snap : restored a d)
    (target : Discharge.Target String P) (found : Duty String P) (cut seen : Surety.Moment)
    (history : Delay.Case String P)
    (source : ((book a d).throughDate a.knownThrough).findDuty target = .ok found)
    (read : o.ledger.book.history target cut seen = .ok history) :
    (∀ e ∈ found.case.ends, (e.established.atTime seen).isSome → e ∈ history.ends) ∧
    history = {found.case with ends := history.ends,schedule := {found.case.schedule with completeThrough := cut}} := by
  obtain ⟨_,e,other,fr,_⟩ := valid
  have eq := same_duty a snap other
  subst e
  have current : o.ledger.book.findDuty target = .ok found := by
    rw [fr.2]
    exact source
  exact o.ledger.book.history_preserves_facts target found cut seen history current read

/-- Выбор трактовки может изменить проводки, но обязанность по цене,
книга до проводок и горизонт сведений восстанавливаются одинаково. -/
theorem readings (v : Mode) (q : Result P) (one : shared a o)
    (two : shared {a with reading := v} q) :
    o.ledger.asOf = q.ledger.asOf ∧
    q.ledger.book = {o.ledger.book with records := q.ledger.book.records} := by
  obtain ⟨_,d,first,fr,_⟩ := one
  obtain ⟨_,e,second,fr',_⟩ := two
  have eq := same_duty a first second
  subst e
  exact ⟨fr.1.trans fr'.1.symm,by rw [fr.2,fr'.2]; rfl⟩

theorem other_recipient (valid : shared a o)
    (wrong : a.history.notice.recipient ≠ o.holder) :
    o.ledger.entries = [] ∧ o.applied = 0 ∧ o.holderRemaining = o.holderBefore := by
  obtain ⟨_,_,_,_,idle | posted⟩ := valid
  · exact ⟨idle.1,by simp [Result.applied,Setoff.Result.applied,idle.1],
      by simp [Result.holderRemaining,Result.applied,Setoff.Result.applied,idle.1]⟩
  · exact False.elim (wrong posted.1)

end Obligations.Audit.AssignedExecution
