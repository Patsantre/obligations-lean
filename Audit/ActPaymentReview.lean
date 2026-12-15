import Audit.ActPaymentWindow

namespace Obligations.Audit.ActPayments
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods ArchiveAdjustment
open CourtAwardParagraphs CourtArchiveRealization CourtCappedHistory Damages
open SettlementPaths (Date)
open Surety (Moment)
variable {K P T : Type} [DecidableEq K] [DecidableEq P]

open ArchiveChangeReview (Member dates claims chosen Result)
variable (s : Source K P) (es : List (Entry K P)) (ts : List Detail) (h : Moment)

def feasible := Joint s es (dates ts) (claims ts)
def ready := Ready s es (dates ts)

theorem consistent_iff : audit s es ts h = .consistent ↔
    ready s (known es h) (through ts h) ∧ courtRange s.hearing ≠ .openMinimum ∧
    feasible s (known es h) (through ts h) := by
  rw [audit,ArchiveChangeReview.consistent_iff]
  exact ⟨fun ⟨ok,c,j⟩ => ⟨ok,c,(joint_iff _ _ _ ok _).mpr j⟩,
    fun ⟨ok,c,j⟩ => ⟨ok,c,(joint_iff _ _ _ ok _).mp j⟩⟩

theorem conflict_iff : audit s es ts h = .conflict ↔
    ready s (known es h) (through ts h) ∧ courtRange s.hearing ≠ .openMinimum ∧
    ¬feasible s (known es h) (through ts h) := by
  rw [audit,ArchiveChangeReview.conflict_iff]
  exact ⟨fun ⟨ok,c,j⟩ => ⟨ok,c,fun w => j ((joint_iff _ _ _ ok _).mp w)⟩,
    fun ⟨ok,c,j⟩ => ⟨ok,c,fun w => j ((joint_iff _ _ _ ok _).mpr w)⟩⟩

theorem invalid_iff : audit s es ts h = .invalid ↔ ¬ready s (known es h) (through ts h) :=
  ArchiveChangeReview.invalid_iff ..

theorem unresolved_iff : audit s es ts h = .unresolved ↔
    ready s (known es h) (through ts h) ∧ (courtRange s.hearing).admits none :=
  ArchiveChangeReview.unresolved_iff ..

theorem gap (missing : (courtRange s.hearing).admits none)
    (o : Option K → Outcome) (r : Member ts → Option Amounts)
    (w : Realization s es (dates ts) o r) (t : Member ts) :
    r t = none ∧ ∀ k, ledger (r t) k = none := by
  let x := o (key es (dates ts t).known)
  have a : (courtRange s.hearing).admits x.choice := (w.1 t).1
  have eq : x.choice = none := by
    cases e : courtRange s.hearing <;> cases f : x.choice <;>
      simp [e,f,CourtAwardRange.Awards.admits] at a missing ⊢
  have p := (w.2.1 t).1
  change extract _ _ x.choice = .ok (r t) at p
  rw [eq,extract] at p
  rw [← Except.ok.inj p]
  exact ⟨rfl,fun _ => rfl⟩

theorem snapshot (pass : audit s es ts h = .consistent) :
    let xs := through ts h
    let ys := known es h
    ∃ r, Realization s ys (dates xs) (chosen s ys xs) r ∧
      ∀ t : Member xs, let d := dates xs t
        extract (view s es d) d (chosen s ys xs (key es d.known)).choice = .ok (r t) := by
  obtain ⟨r,w,p⟩ := outputs _ _ _ pass
  refine ⟨r,w,?_⟩
  intro t
  have le := ((member ts h t.val).mp t.property).2
  have e := (p t).1
  unfold rowAt view key at e
  rw [preserve es h (dates (through ts h) t).known le] at e
  exact e

end Obligations.Audit.ActPayments
