import Audit.BookTracePayment
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


open Identity Sales.Timed
variable {r : Profile} {I : Type}

inductive Cash where
  | credit | excess | repeated | closing | untouched
  deriving DecidableEq

def Cash.key : Cash → Key
  | .credit => .credit
  | .excess => .excess
  | .repeated => .repeated
  | .closing => .closing
  | .untouched => .untouched

def amounts (d : Identity.Case Id Party r) (k : Cash) :=
  atBalance d.p d.a d.b d.other 0 k.key

theorem ledger_value (d : Identity.Case Id Party r) (xs : Lawsuits Id Party)
    (y : (planOf d).Result) (w : Witness (planOf d).model ((planOf d).view xs) y) (k : Cash) :
    (planOf d).ledger y k.key = some (amounts d k) := by
  obtain ⟨n,eq,l,u⟩ := ((planOf d).projection xs _).mp ⟨y,w,rfl⟩ k.key
  rw [eq]
  apply congrArg some
  cases k <;> exact Nat.le_antisymm u l

theorem preserved_value {s t : Origin.Source Party r} (h : Preserved s t) :
    amounts t.book = amounts s.book := by
  have a := t.book.before
  have b := t.book.after
  rw [h.payments,s.book.before] at a
  rw [h.payments,s.book.after] at b
  funext k
  unfold amounts
  rw [h.payments,h.other,← Except.ok.inj a,← Except.ok.inj b]

variable (src : I → Origin.Source Party r)
local notation "DS" => Sales.Timed.revised (books (original src)) (correction src)
local notation "F" => family DS everywhere
local notation "U" => point (I := Copy src) (P := Party) (r := r)
local notation "Plans" => fun i => planOf (expanded DS i)

theorem every_version (y : Portfolio.Answers Plans) (w : Witness F U y)
    (v : Version (Copy src) Party) (k : Cash) :
    (planOf (expanded DS v)).ledger (y v) k.key = some (amounts (src v.1.1).book k) := by
  have base : Witness (Portfolio.combined Plans (commonFields DS) (fun u => u = Prod.snd)) U y :=
    ⟨w.1.1.1,w.2⟩
  exact ledger_value _ v.2 _ (((Portfolio.witness_iff ..).mp base).2 v) k

end OriginTrace
end Obligations.Audit.BookFill.Intake
