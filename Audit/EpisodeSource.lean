import Audit.ActorEvidence
import Audit.LossParagraphs

namespace Obligations.Audit.EpisodeSource
open Consistency Composition Damages PerformanceActors CourtOffsetConsistency
open ResidualInterest ActorEvidence
open Surety (Moment)
open AwardArchive (Request)

structure Source (K P : Type) where
  claim : Responsibility.Case K P
  first : Conduct K P
  rest : List (Conduct K P)
  archive : File K P
  hearing : Hearing K P
  tariff : TariffFile K P
  interest : Terms K P

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (d : Source K P) (r : Request)

def acts := d.first :: d.rest

def day (stamp : Moment) (n : Nat) : Moment :=
  ⟨n,if n = stamp.day then stamp.withinDay else 0⟩

def liability := (d.claim.decide d.claim.ref.occurred r.known).liability

def incident (x : Penalty.Incident K P) :=
  {x with responsibleOn := fun n => (d.claim.decide (day d.claim.ref.occurred n) r.known).liability}

def tariff : TariffFile K P := {d.tariff with incident := incident d r d.tariff.incident}
def interest : Terms K P :=
  {d.interest with account := {d.interest.account with incident := incident d r d.interest.account.incident}}

def matchesRef (ref : Ref K P) (i : Penalty.Incident K P) :=
  i.debtId = ref.duty ∧ i.debtor = ref.debtor ∧ i.creditor = ref.creditor

def scope :=
  d.archive.ref = d.claim.ref ∧ d.hearing.ref = d.claim.ref ∧ d.tariff.ref = d.claim.ref ∧
  d.interest.account.ref = d.claim.ref ∧ matchesRef d.claim.ref d.tariff.incident ∧
  matchesRef d.claim.ref d.interest.account.incident

instance : Decidable (scope d) := by unfold scope matchesRef; infer_instance

def dates := r.known.before r.cut = false ∧ d.archive.completeThrough.before r.cut = false ∧
  r.cut.before d.claim.ref.occurred = false

instance : Decidable (dates d r) := by unfold dates; infer_instance

def qualify : Except (Issue K) (File K P × Penalty.Liability) :=
  if ¬ scope d then .error .scope else
  if ¬ dates d r then .error .chronology else do
    check r.cut r.known d.first.ref d.claim.ref (acts d) (acts d)
    let f ← d.claim.fileAt d.archive r.known
    return (f,liability d r)

variable (f : File K P) (status : Penalty.Liability)

structure Qualified : Prop where
  identity : scope d
  clock : dates d r
  actors : ∀ x ∈ acts d, linked x r.cut r.known d.first.ref d.claim.ref (acts d)
  file : d.claim.fileAt d.archive r.known = .ok f
  finding : liability d r = status

theorem qualify_iff : qualify d r = .ok (f,status) ↔ Qualified d r f status := by
  constructor
  · intro ok
    unfold qualify at ok
    split at ok
    · contradiction
    rename_i identity
    split at ok
    · contradiction
    rename_i clock
    cases checked : check r.cut r.known d.first.ref d.claim.ref (acts d) (acts d) with
    | error err => simp [checked,bind,Except.bind] at ok
    | ok u =>
      cases u
      cases read : d.claim.fileAt d.archive r.known with
      | error err => simp [checked,read,bind,Except.bind] at ok
      | ok file =>
        simp [checked,read,bind,Except.bind,pure,Except.pure] at ok
        obtain ⟨rfl,same⟩ := ok
        exact ⟨Classical.byContradiction identity,Classical.byContradiction clock,(check_iff ..).mp checked,read,same⟩
  · rintro ⟨id,clock,actors,read,rfl⟩
    simp [qualify,id,clock,(check_iff ..).mpr actors,read,bind,Except.bind,pure,Except.pure]

theorem daily (i : Penalty.Incident K P) (id : matchesRef d.claim.ref i) :
    d.claim.incident d.claim.ref i r.known = .ok (incident d r i) := by
  simp [Responsibility.Case.incident,id.1,id.2.1,id.2.2,incident,day]
  rfl

theorem onset (i : Penalty.Incident K P) :
    (incident d r i).responsibleOn d.claim.ref.occurred.day = liability d r := by
  simp [incident,day,liability]

theorem file_identity (ok : Qualified d r f status) :
    f.ref = d.claim.ref ∧ f.completeThrough = d.archive.completeThrough ∧
    f.receipts = d.archive.receipts ∧ f.heads = d.archive.heads ∧ f.penalty = d.archive.penalty := by
  have eq := ok.file
  simp only [Responsibility.Case.fileAt,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at eq
  split at eq
  · contradiction
  cases eq
  exact ⟨ok.identity.1,rfl,rfl,rfl,rfl⟩

def history : ResponsibilityConsistency.History K P :=
  ⟨d.claim,AwardArchive.atDate f r,d.tariff.incident⟩

theorem ready (ok : Qualified d r f status) :
    (ResponsibilityConsistency.model K P).admissible ⟨history d r f,r.cut,r.known,()⟩ := by
  have same := file_identity _ _ _ _ ok
  have id := ok.identity.2.2.2.2.1
  have complete : f.completeThrough.before r.cut = false := by rw [same.2.1]; exact ok.clock.2.1
  exact ⟨same.1.symm,id.1,id.2.1,id.2.2,ok.clock.1,complete,ok.clock.2.2⟩

theorem responsibility (ok : Qualified d r f status) :
    Witness (ResponsibilityConsistency.model K P) ⟨history d r f,r.cut,r.known,()⟩ status := by
  obtain ⟨v,w⟩ := ResponsibilityConsistency.episode_realizable _ (ready _ _ _ _ ok)
  have eq : v = liability d r := w.1
  exact (eq.trans ok.finding) ▸ w

def gate (k : Type) : Penalty.Liability → Except (Issue k) Bool
  | .liable => .ok true
  | .excused => .ok false
  | .unknown => .error .liabilityEvidence

theorem effects (ok : Qualified d r f status) :
    (AwardArchive.atDate f r).actionable (some ⟨d.claim.ref,.episode status⟩) r.cut r.known =
      gate K status ∧
    (tariff d r).incident.responsibleOn d.claim.ref.occurred.day = status ∧
    (interest d r).account.incident.responsibleOn d.claim.ref.occurred.day = status := by
  refine ⟨?_,(onset d r _).trans ok.finding,(onset d r _).trans ok.finding⟩
  have same := file_identity _ _ _ _ ok
  cases status <;> simp [File.actionable,AwardArchive.atDate,same.1,same.2.1,ok.clock.1,ok.clock.2.1,ok.clock.2.2,Breach.liability,gate,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]

end Obligations.Audit.EpisodeSource
