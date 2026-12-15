import Audit.BookCarryJoint
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]

open Origin
variable (src : I → Source P sarbash) (ds : I → Record String P)
theorem ledger_exact (payment : ConsecutivePayments String P)
    (out : PostedPayments String P) (bank : BankSource P) (penalty : Option Nat)
    (amounts : I → Int) (source : originals ds = books src)
    (rows : ∀ i j, (ds i).rows = (ds j).rows)
    (hp : ∀ i, (src i).book.p = payment) (ho : ∀ i, (src i).book.out = out)
    (hb : ∀ i, (src i).bank = bank) (hc : ∀ i, (src i).penalty = penalty)
    (hd : ∀ i, (src i).difference = some (amounts i)) :
    joint ds (ties src) ↔ ∀ i j, amounts i = amounts j := by
  have pay i j := (hp i).trans (hp j).symm
  have old : consistentFacts (books src) (fun _ => []) :=
    ⟨fun i j _ => pay i j,fun i j _ => ⟨congrArg (·.file) ((ho i).trans (ho j).symm),
      congrArg (·.demand) (pay i j),congrArg (·.imputation) (pay i j),rfl⟩⟩
  have eq (i j) : (ds i).source.p = (ds j).source.p := by
    change (originals ds i).p = (originals ds j).p
    rw [source]
    exact pay i j
  have shared : Common ds := ⟨fun i j _ => eq i j,fun i j _ => ⟨eq i j,rows i j⟩⟩
  rw [revisited _ _ shared,source,← baseline_iff _ _ old]
  exact one_file src payment out bank penalty amounts hp ho hb hc hd

end Obligations.Audit.BookFill.Sales.Timed
