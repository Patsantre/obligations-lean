import Audit.BookTraceLinked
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


variable (n a b : Nat)
def filesWithBalances (i : Bool) := forms ((n,i),if i then b else a)

def sameBalance (v : Bool → Cash → Nat) := v false .untouched == v true .untouched

theorem unlinked : reconstructed (filesWithBalances n a b) (fun _ => false) sarbash := by
  apply (from_documents ..).mpr
  intro i j
  exact (from_documents ..).mp varies ((n,i),if i then b else a) ((n,j),if j then b else a)

theorem read_balance (i : Bool) :
    totals (filesWithBalances n a b) i .untouched = if i then b else a := by
  obtain ⟨ts,_⟩ := unlinked n a b
  let t := ts i
  unfold totals
  rw [extract_exact t]
  change t.start.book.other = _
  have orig := Option.some.inj (((Desk.read_exact _ _).mpr t.original).symm.trans
    ((Desk.read_exact _ _).mpr (documents ((n,i),if i then b else a))))
  rw [t.other,decode_unique _ _ orig rfl]
  rfl

theorem linked_balance {law : Law} (h : coversSources String sarbash law) :
    linked (filesWithBalances n a b) (fun _ => false) law (fun v => sameBalance v = true) ↔ a = b := by
  rw [linked_exact,governed_exact _ _ h,and_iff_right (unlinked n a b)]
  simp [sameBalance,read_balance]

theorem check_balance :
    testCash (filesWithBalances n a b) (fun _ => false) [false,true] sameBalance = true ↔ a = b := by
  obtain ⟨law,h⟩ := contextual105 String
  exact (testCash_exact _ _ law _ (by intro i; cases i <;> simp) _ h).trans (linked_balance n a b h)

end OriginTrace
end Obligations.Audit.BookFill.Intake
