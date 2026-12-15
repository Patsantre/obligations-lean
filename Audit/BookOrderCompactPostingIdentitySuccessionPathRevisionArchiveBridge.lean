import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveJoint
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

variable (reg : Register P)
theorem indexedFile (h : assembled old new kind docs reg) (c : Card P)
    (m : c ∈ indexCards old new) :
    reg (code c.target) = some (.sequence (groupFor kind docs c)) := by
  obtain ⟨index,u,g⟩ := h
  rw [g,u.1 _ m]
  rfl

theorem oldFile (h : assembled old new kind docs reg) (c : Card P) (m : c ∈ obligations old) :
    reg (code c.target) = some (.sequence (groupFor kind docs c)) :=
  indexedFile _ _ _ _ _ h _ (List.mem_append_of_mem_left _ m)

theorem newFile (h : assembled old new kind docs reg)
    (k : declared old new reg (detect old new)) (c : Card P) (m : c ∈ obligations new) :
    update reg (detect old new) (code c.target) = some (.sequence (groupFor kind docs c)) := by
  cases e : amountFor (detect old new) (code c.target) with
  | none =>
    have u := indexedFile _ _ _ _ _ h c (List.mem_append_of_mem_right _
      (List.mem_filter.mpr ⟨m,by rw [e]; rfl⟩))
    rw [update,e,u]
  | some n =>
    obtain ⟨f,w,t,a,b⟩ := k.1 _ (selected _ _ _ e)
    change reg (code c.target) = some (.sequence f) at w
    change code f.source.target = code c.target at t
    change (resize f n).source ∈ obligations new at b
    have y := oldFile _ _ _ _ _ h _ a
    rw [t,w] at y
    have file : f = groupFor kind docs f.source := Material.sequence.inj (Option.some.inj y)
    obtain ⟨g,G⟩ := k.2
    have v := G.1 _ b
    change g (code f.source.target) = some (resize f n).source at v
    rw [t,G.1 _ m] at v
    have eq := Option.some.inj v
    rw [update,e,w]
    change some (Material.sequence (resize f n)) = _
    have z : resize f n = groupFor kind docs (resize f n).source := by
      exact congrArg (fun x => resize x n) file
    rw [z,← eq]

end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
