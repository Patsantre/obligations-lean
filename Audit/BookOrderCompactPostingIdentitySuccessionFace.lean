import Audit.BookOrderCompactPostingIdentitySuccessionCaps
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession

def whole (c : Card P) (t : Moment) : Span P := ⟨c.target,t,0,c.face⟩

def clear (r : Setoff.Result P) (v : Frame P) (p : Probe P) : Except Issue Bool :=
  if (v.parties p.unit).isSome then .ok true
  else (outstanding r p).map (fun n => decide (n = 0)) |>.mapError Issue.ledger

def scan (r : Setoff.Result P) (v : Frame P) : List (Probe P) → Except Issue Bool
  | [] => .ok true
  | p :: ps => do
    let x ← clear r v p
    let y ← scan r v ps
    return x && y

def covered (r : Setoff.Result P) (v : Frame P) (ps : List (Probe P)) :=
  ∀ p ∈ ps, v.parties p.unit = none → outstanding r p = .ok 0

theorem clear_exact (r : Setoff.Result P) (v : Frame P) (p : Probe P) :
    clear r v p = .ok true ↔ (v.parties p.unit = none → outstanding r p = .ok 0) := by
  cases h : v.parties p.unit <;> cases k : outstanding r p <;>
    simp [clear,h,k,Except.map,Except.mapError]

theorem scan_exact (r : Setoff.Result P) (v : Frame P) (ps : List (Probe P)) :
    scan r v ps = .ok true ↔ covered r v ps := by
  induction ps with
  | nil => simp [scan,covered]
  | cons p ps ih =>
    unfold covered at *
    rw [List.forall_mem_cons,← ih,← clear_exact]
    cases h : clear r v p <;> cases k : scan r v ps <;>
      simp [scan,h,k,bind,Except.bind,pure,Except.pure]

theorem location (s : Span P) (n : Nat) (p : Probe P) (m : p ∈ cells s n) :
    p.target = s.target ∧ p.cut = s.cut := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨rfl,rfl⟩
    exact ih e

theorem carried (a : State) (r : Setoff.Result P) (v : Frame P) (cut : Moment)
    (ok : covered r v (cells (whole v.source cut) v.source.face))
    (h : accountsFor r a (whole v.source cut)) (i : Nat)
    (m : i < v.source.face) (gone : v.parties i = none) :
    a (code v.source.target) cut i := by
  obtain ⟨p,u,rfl⟩ := (units (whole v.source cut) v.source.face i).mpr (by simp [whole,m])
  obtain ⟨x,e,k⟩ := h.1 p u
  rw [ok _ u gone] at e
  cases e
  have b := (single r a p 0 (ok _ u gone)).mpr k
  have member := (b p.unit (Nat.le_refl _) (Nat.lt_succ_self _)).mpr rfl
  have w := location _ _ _ u
  change a (code p.target) p.cut p.unit at member
  rw [w.1,w.2] at member
  exact member

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
