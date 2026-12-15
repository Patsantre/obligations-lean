import Audit.ActPaymentHistory
import Audit.RegistryEvidence

namespace Obligations.Audit.ActPayments
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveAdjustment
open CourtAwardParagraphs CourtArchiveRealization CourtCappedHistory Damages
open SettlementPaths (Date)
open Surety (Moment)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]

open ArchiveChangeReview (Member dates claims chosen Result)
variable (s : Source K P) (es : List (Entry K P)) (ts : List Detail) (h : Moment)

def known := es.filter fun e => !h.before e.known
def through := ts.filter fun t => !h.before t.known

theorem member (t : Detail) :
    t ∈ through ts h ↔ t ∈ ts ∧ h.before t.known = false := by
  simp [through,List.mem_filter]

def notices := es.map fun e => (⟨e.known,e⟩ : RegistryEvidence.Notice (Entry K P))

theorem projection (episode cut : Moment) (occurred : cut.before episode = false) :
    (RegistryEvidence.slice (fun _ => episode) (notices es) cut h).map RegistryEvidence.Notice.body =
    known es h := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases late : h.before e.known <;>
      simp [RegistryEvidence.slice,notices,RegistryEvidence.visible,known,List.filter,occurred,late] at ih ⊢ <;>
      exact ih

theorem preserve (t : Moment) (le : h.before t = false) :
    active t (known es h) = active t es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases late : h.before e.known with
    | false => simp [known,List.filter,late,active] at ih ⊢; rw [ih]
    | true =>
      have future : t.before e.known = true := by
        cases a : t.before e.known with
        | true => rfl
        | false => exact absurd (DatedObservations.le_trans a le) (by simp [late])
      simp [known,List.filter,late,active,future] at ih ⊢
      exact ih

def audit := ArchiveChangeReview.audit s (known es h) (through ts h)

def rowAt (d : Observation) :=
  extract (view s es d) d (chosen s es ts (key es d.known)).choice

theorem outputs (pass : ArchiveChangeReview.audit s es ts = .consistent) :
    ∃ r, Realization s es (dates ts) (chosen s es ts) r ∧
      ∀ t : Member ts, rowAt s es ts (dates ts t) = .ok (r t) ∧
        let d := dates ts t
        let x := chosen s es ts (key es d.known)
        claims ts t x.choice (x.balances d.cut d.known) := by
  obtain ⟨ok,_,j⟩ := (ArchiveChangeReview.consistent_iff ..).mp pass
  obtain ⟨w,p⟩ := ArchiveChangeReview.sound _ _ _ ok ((ArchiveChangeReview.exact _ _ _ ok).mpr j)
  obtain ⟨r,q⟩ := (extend _ _ _ ok _).mp w
  exact ⟨r,q,fun t => ⟨(q.2.1 t).1,p t.val t.property⟩⟩

end Obligations.Audit.ActPayments
