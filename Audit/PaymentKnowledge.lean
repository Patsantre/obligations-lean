import Audit.PaymentDifference

namespace Obligations.Audit.PaymentKnowledge
open Consistency Composition DocumentArchive BalanceHistory SettlementPaths SettlementSeries
open SettlementDocuments (Separate)
open Surety (Moment)
open DatedObservations (le_trans)
variable {I : Type} [DecidableEq I]
abbrev Archive (I : Type) := RegistryEvidence.File (Line I)
variable (old : List Receipt) (xs : Archive I) (s t : Date)

def archive (u : Moment) : File I :=
  (xs.filter fun d => !u.before d.received).map RegistryEvidence.Notice.body

def observed := batch (archive xs s.knownThrough) s.cut
def valid := DocumentArchive.Valid old (archive xs s.knownThrough) s.cut
def later := t.cut.before s.cut = false ∧ t.knownThrough.before s.knownThrough = false

theorem ordered (p : Line I) :
    p ∈ visible (archive xs s.knownThrough) s.cut ↔
      ∃ d ∈ RegistryEvidence.slice (fun x => x.claim.atTime) xs s.cut s.knownThrough,
        d.body = p := by
  rw [visible_iff,archive,List.mem_map]
  constructor
  · rintro ⟨⟨d,h,rfl⟩,le⟩
    obtain ⟨m,on⟩ := List.mem_filter.mp h
    exact ⟨d,(RegistryEvidence.member ..).mpr ⟨m,le,by simpa using on⟩,rfl⟩
  rintro ⟨d,h,rfl⟩
  obtain ⟨m,le,on⟩ := (RegistryEvidence.member ..).mp h
  exact ⟨⟨d,List.mem_filter.mpr ⟨m,by simp [on]⟩,rfl⟩,le⟩

theorem subset (le : later s t) (p : Line I)
    (m : p ∈ visible (archive xs s.knownThrough) s.cut) :
    p ∈ visible (archive xs t.knownThrough) t.cut := by
  obtain ⟨d,h,rfl⟩ := (ordered ..).mp m
  obtain ⟨q,b,c⟩ := (RegistryEvidence.member ..).mp h
  exact (ordered ..).mpr ⟨d,(RegistryEvidence.member ..).mpr
    ⟨q,le_trans b le.1,le_trans c le.2⟩,rfl⟩

theorem earlier (ok : valid old xs t) (le : later s t) : valid old xs s := by
  have sub := subset xs s t le
  exact ⟨fun p h q m => ok.1 _ (sub p h) _ (sub q m),fun p h => ok.2 _ (sub p h)⟩

def additions := difference (observed xs s) (observed xs t)
def extra (i : I) := amount (additions xs s t) i
def paid (i : I) := amount (observed xs s) i

theorem additions_iff (ok : valid old xs t) (le : later s t) (p : Line I) :
    p ∈ additions xs s t ↔
      (∃ d ∈ RegistryEvidence.slice (fun x => x.claim.atTime) xs t.cut t.knownThrough, d.body = p) ∧
      ¬ ∃ d ∈ RegistryEvidence.slice (fun x => x.claim.atTime) xs s.cut s.knownThrough, d.body = p := by
  rw [additions,fresh,observed,observed,batch,batch,
    DocumentArchive.member _ ok.1,DocumentArchive.member _ (earlier old xs s t ok le).1,
    ordered,ordered]

theorem balance (ok : valid old xs t) (le : later s t) (i : I) :
    paid xs s i + extra xs s t i = paid xs t i := by
  have prior := earlier old xs s t ok le
  apply split _ _ i (DocumentArchive.separate _ prior.1) (DocumentArchive.separate _ ok.1)
  intro p h
  exact (DocumentArchive.member _ ok.1 _).mpr
    (subset xs s t le p ((DocumentArchive.member _ prior.1 _).mp h))

theorem transition (ok : valid old xs t) (le : later s t)
    (clock : t.knownThrough.before t.cut = false) (i : I) (debt : Option Nat) :
    Transition t (extra xs s t i) (ledger debt (paid xs s i)) (ledger debt (paid xs t i)) := by
  rw [← balance old xs s t ok le i]
  exact BalanceHistory.transition t clock _ _ _

end Obligations.Audit.PaymentKnowledge
