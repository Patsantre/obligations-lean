import Audit.CourtArchiveRealization

/- Все срезы относятся к одному делу. Наблюдаемые денежные итоги
накладываются отдельно от правил книги. -/
namespace Obligations.Audit.ArchiveCalendar
open CourtArchiveRealization CourtAwardParagraphs CourtAwardRange CourtCappedAward Damages
open CourtOffsetConsistency (Hearing TariffFile)

structure Source (K P : Type) where
  hearing : Hearing K P
  terms : TariffFile K P
  file : File K P

variable {K P T : Type} [DecidableEq K] [DecidableEq P]
variable (s : Source K P)

def canonical (n : Option Nat) : Outcome :=
  ⟨n,fun cut known => n.bind fun v =>
    let c := (Observation.mk cut known 0).fromFile s.file
    (balancesAt (c.view s.hearing).assessment c.file v).toOption⟩

def Valid (d : Observation) := Checked s.hearing s.terms s.file [d]
def AtDate (d : Observation) (o : Outcome) := fits s.hearing s.terms s.file [d] o

theorem determined (d : Observation) (ok : Valid s d) (o : Outcome) (w : AtDate s d o) :
    o.balances d.cut d.known = (canonical s o.choice).balances d.cut d.known := by
  have branch := (w.2 d (.head _)).2.2.2
  cases h : o.choice with
  | none => rw [h] at branch; exact branch.2
  | some n =>
    rw [h] at branch
    obtain ⟨pair,saved,all⟩ := branch
    obtain ⟨b⟩ := ok.accounts d (.head _)
    rw [saved]
    exact (congrArg Except.toOption ((supports_exact ..).mp (all b))).symm

theorem normalize (d : Observation) (ok : Valid s d) (o : Outcome) (w : AtDate s d o) :
    AtDate s d (canonical s o.choice) := by
  refine ⟨w.1,?_⟩
  intro u m
  have e : u = d := by simpa using m
  subst u
  obtain ⟨tariff,court,doc,branch⟩ := w.2 d m
  refine ⟨tariff,court,doc,?_⟩
  change (match o.choice with
    | none => _ ∧ (canonical s o.choice).balances d.cut d.known = none
    | some n => ∃ pair, (canonical s o.choice).balances d.cut d.known = some pair ∧
        ∀ b : Basis s.hearing (d.fromFile s.file), supports b n pair)
  rw [← determined s d ok o w]
  exact branch

theorem single (d : Observation) (ok : Valid s d) (n : Option Nat) :
    AtDate s d (canonical s n) ↔ (courtRange s.hearing).admits n ∧
      ∀ record, (d.fromFile s.file).file.penalty = some record → n = some record.decision.awarded := by
  constructor
  · intro w
    exact ⟨w.1,(w.2 d (.head _)).2.2.1⟩
  · rintro ⟨allowed,seen⟩
    obtain ⟨o,e,w⟩ := (extends_iff s.hearing s.terms s.file [d] ok n).mpr
      ⟨allowed,fun record ⟨u,m,h⟩ => seen record (by
        have z : u = d := by simpa using m
        subst u
        exact h)⟩
    rw [← e]
    exact normalize s d ok o w

private theorem original (d : Observation) (r : PenaltyAward K P)
    (visible : (d.fromFile s.file).file.penalty = some r) : s.file.penalty = some r := by
  cases h : s.file.penalty with
  | none => simp [Observation.fromFile,h,Option.filter] at visible
  | some v =>
    simp [Observation.fromFile,h,Option.filter] at visible
    exact congrArg some visible.2

variable (dates : T → Observation)
def Calendar (o : Outcome) :=
  (courtRange s.hearing).admits o.choice ∧ ∀ t, AtDate s (dates t) o

theorem simultaneous (ok : ∀ t, Valid s (dates t)) :
    ∃ n, Calendar s dates (canonical s n) := by
  by_cases seen : ∃ t, ∃ r, ((dates t).fromFile s.file).file.penalty = some r
  · obtain ⟨t,r,doc⟩ := seen
    obtain ⟨o,w⟩ := jointly_realizable _ _ _ _ (ok t)
    refine ⟨o.choice,w.1,fun u => (single s _ (ok u) _).mpr ⟨w.1,?_⟩⟩
    intro q h
    have same := Option.some.inj ((original s _ _ h).symm.trans (original s _ _ doc))
    rw [same]
    exact (w.2 _ (.head _)).2.2.1 r doc
  · have empty : Checked s.hearing s.terms s.file [] := by
      constructor <;> intro d m <;> contradiction
    obtain ⟨o,w⟩ := jointly_realizable _ _ _ _ empty
    exact ⟨o.choice,w.1,fun u => (single s _ (ok u) _).mpr
      ⟨w.1,fun q h => False.elim (seen ⟨u,q,h⟩)⟩⟩

end Obligations.Audit.ArchiveCalendar
