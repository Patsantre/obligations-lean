import Audit.BookPaymentTests

namespace Obligations.Audit.BookPayments
open Consistency Composition BookReadings PaymentAllocation PartialPerformance
open PartialPerformanceConsistency (partialOffer Outcome)
variable (rs : List Record) (h : Horizon) (r : Profile) (o : Ledger rs)
  (locals) (w : Witness (review rs r) (assess (date h) r) (o,locals))
  (ok : ready (rows rs))

theorem refusal (i : Fin rs.length) (s : Side) :
    Witness partialOffer (offer (rows rs i) s) (o (i,.refusal s)) ∧
    o (i,.credited s) = (offer (rows rs i) s).history.offer.offered := by
  obtain ⟨vs,all,rfl⟩ := (BookPayments.exact (rows rs) ok (assess (date h) r)
    (domain (scope (rows rs)) r) o).mp ⟨locals,w⟩
  exact ⟨all i s,rfl⟩

end Obligations.Audit.BookPayments

namespace Obligations.Audit.BookPaymentTests
open Consistency Composition BookPayments BookReadings PaymentAllocation
open PartialPerformanceConsistency (Outcome)

def singleFile := input (contract [11]) day opening first
def single : Record :=
  let d := (post singleFile).toOption.get (by rfl)
  ⟨singleFile,d,rfl⟩

theorem simultaneous :
    ∃ o : Ledger [single], ∃ locals, Witness (review [single] sarbash) (assess (date day) sarbash)
      (o,locals) ∧ o (⟨0,by decide⟩,.credited .first) = (50 : Nat) ∧ o (⟨0,by decide⟩,.credited .second) = (50 : Nat) ∧
      o (⟨0,by decide⟩,.refusal .first) = Outcome.refusalAllowed ∧
      o (⟨0,by decide⟩,.refusal .second) = Outcome.acceptanceRequired := by
  have scopeOk := in_scope (contract [11]) day start opening [first] [single] rfl
  obtain ⟨⟨o,locals⟩,w⟩ := (works (rows [single]) sarbash).2 (assess (date day) sarbash) ⟨scopeOk,rfl⟩
  obtain ⟨a,x⟩ := refusal [single] day sarbash o locals w scopeOk.1 ⟨0,by decide⟩ .first
  obtain ⟨b,y⟩ := refusal [single] day sarbash o locals w scopeOk.1 ⟨0,by decide⟩ .second
  refine ⟨o,locals,w,x,y,a.2 .mayRefuse () .mayRefuse ?_,b.2 .mustAccept () .mustAccept ?_⟩
  · refine ⟨rfl,⟨id,id⟩,⟨by decide,by decide⟩,?_⟩
    rintro ⟨_,e,_⟩
    contradiction
  · exact ⟨rfl,⟨id,id⟩,⟨by decide,by decide⟩,.custom,rfl,rfl⟩

end Obligations.Audit.BookPaymentTests
