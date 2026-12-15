import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveKeys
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
namespace Path
namespace Revision
namespace Archive
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))

variable (z : Snapshot P) (r : Setoff.Result P)

def checkFile (seen : Moment) (f : File P) : Except Issue Bool := do
  let _ ← (run seen seen (chronological f)).mapError Issue.path
  inspectDates r f.source.target (visible seen f)

def supportedFile (seen : Moment) (f : File P) :=
  (∃ a, possible seen seen f a) ∧ ∀ d ∈ visible seen f, openAt r f.source.target d

theorem file_exact (seen : Moment) (f : File P) :
    checkFile r seen f = .ok true ↔ supportedFile r seen f := by
  simp only [supportedFile,← recover,← inspectDates_exact]
  cases h : run seen seen (chronological f) <;>
    simp [checkFile,h,Except.mapError,bind,Except.bind]

def checkCards (seen : Moment) : List (Card P) → Except Issue Bool
  | [] => .ok true
  | c :: cs => do
    let a ← checkFile r seen (groupFor kind docs c)
    let b ← checkCards seen cs
    return a && b

theorem cards_exact (seen : Moment) (cs : List (Card P)) :
    checkCards kind docs r seen cs = .ok true ↔
      ∀ c ∈ cs, supportedFile r seen (groupFor kind docs c) := by
  induction cs with
  | nil => simp [checkCards]
  | cons c cs ih =>
    rw [List.forall_mem_cons,← ih,← file_exact]
    cases a : checkFile r seen (groupFor kind docs c) <;>
      cases b : checkCards kind docs r seen cs <;>
      simp [checkCards,a,b,bind,Except.bind,pure,Except.pure]

def checkBook : Except Issue Bool := do
  let t ← (resultOf z).mapError Issue.ledger
  checkCards kind docs t z.input.seen (obligations z)

def histories := ∃ t, resultOf z = .ok t ∧
  ∀ c ∈ obligations z, supportedFile t z.input.seen (groupFor kind docs c)

theorem history_exact : checkBook kind docs z = .ok true ↔ histories kind docs z := by
  cases h : resultOf z <;> simp [histories,checkBook,h,Except.mapError,bind,Except.bind,cards_exact]

def observed (d : Deed P) :=
  z.input.seen.before (date d) = false ∧ ∃ c ∈ obligations z, code c.target = key d

def observes (d : Deed P) :=
  !z.input.seen.before (date d) && (obligations z).any (fun c => decide (code c.target = key d))

theorem observes_exact (d : Deed P) : observes z d = true ↔ observed z d := by
  simp [observes,observed,List.any_eq_true]

def covered := ∀ d ∈ docs, new.input.seen.before (date d) = false → observed old d ∨ observed new d

def coverage := docs.all fun d => new.input.seen.before (date d) || observes old d || observes new d

theorem coverage_exact : coverage old new docs = true ↔ covered old new docs := by
  simp only [coverage,covered,List.all_eq_true,Bool.or_eq_true,observes_exact]
  constructor
  · intro h d m k
    simpa [k] using h d m
  intro h d m
  cases e : new.input.seen.before (date d) with
  | true => exact .inl (.inl rfl)
  | false => exact (h d m e).elim (fun u => .inl (.inr u)) Or.inr

end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
