import Audit.BookTraceBalance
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

theorem no_default (fs : I → Desk.Form Party Bank) (held : I → Bool)
    (ids : List I) (cover : ∀ i, i ∈ ids) (test : (I → Cash → Nat) → Bool)
    (ok : testCash fs held ids test = true) (i : I) :
    extractCash (fs i) = some (totals fs i) := by
  obtain ⟨ts,_⟩ := (primary105 fs held ids cover).mp (Bool.and_eq_true _ _ |>.mp ok).1
  unfold totals
  rw [extract_exact (ts i)]
  rfl

theorem second_in_reply (x y : PaymentDischargeConsistency.Account → Nat)
    (eq : (⟨paragraph .perform,PUnit.unit,some x⟩ : Reply) =
      ⟨paragraph .perform,PUnit.unit,some y⟩) :
    x (.debt .second) = y (.debt .second) := by
  have same : x = y := by
    injection eq with _ e
    injection e with _ t
    exact Option.some.inj t
  rw [same]

theorem different_replies (s t : Origin.Source Party r) (diff : s.book.other ≠ t.book.other)
    (a : Revision s.book) (b : Revision t.book)
    (xs ys : Lawsuits String Party) {f g : Question → Reply} (u : sound f) (v : sound g) :
    f (query (revise s.book a) xs (paragraph .perform)) ≠
    g (query (revise t.book b) ys (paragraph .perform)) := by
  rw [discharge_output _ _ u,discharge_output _ _ v]
  intro eq
  exact diff (second_in_reply _ _ eq)

end OriginTrace
end Obligations.Audit.BookFill.Intake
