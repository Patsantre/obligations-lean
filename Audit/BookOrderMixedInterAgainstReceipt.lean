import Audit.BookOrderMixedInterAgainstFile
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace OriginSale

variable (s : Titles.Former.Sale P)
def remittance (unit : String) (p : Ticket P) : Nat × PaymentRow P :=
  (p.number,⟨s.proposal.move.right,toString p.number,p.payment.stamp,
    .payAllocated ⟨s.proposal.move.debtor,s.proposal.move.fromParty,.money unit,Titles.Former.amount p,false⟩ 0⟩)

theorem identity (unit : String) (p : Ticket P) : money (remittance s unit p) = point p := rfl
theorem transferKey : move s.id s.proposal = Titles.Former.transfer s := rfl

variable (unit : String) (opening complete : Moment) (due : Nat)
    (xs : Queue P) (other : Ledger P) (basis : AssignedSetoff.Basis P) (n : Setoff.Notice P)

def dossier : File P where
  claim := ⟨s.source.target.duty,s.source.target.debtor,s.source.target.creditor,
    .money unit,s.source.face,true,s.character⟩
  contract := s.source.target.contract
  dueDay := due
  opening := opening
  complete := complete
  first := (s.id,s.proposal)
  scope := {principal := .amount (s.part.hi - s.part.lo)}
  terms := s.terms
  cash := xs.map (remittance s unit)
  letters := s.letters
  proofs := s.proofs
  statement := n
  other := other
  basis := basis

local notation "F" => dossier s unit opening complete due xs other basis n

theorem included (p : Ticket P) (mem : p ∈ xs) :
    point p ∈ Against.keys F ∧ Titles.Former.transfer s ∈ Against.keys F := by
  refine ⟨.tail _ (.tail _ ?_),.tail _ (.head _)⟩
  apply List.mem_append_of_mem_left
  apply List.mem_append_of_mem_left
  apply List.mem_append_of_mem_right
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (remittance s unit) mem,rfl⟩

theorem beforeSale {r : Relation} (hr : chronological r) (p : Ticket P) (mem : p ∈ xs) :
    (stamp (Against.keys F) r (money (remittance s unit p))).before
      (price F (stamp (Against.keys F) r)).chain.base.proposal.move.effective =
    r (point p,Titles.Former.transfer s) := by
  obtain ⟨h,k⟩ := included s unit opening complete due xs other basis n p mem
  exact reflects hr _ _ _ h k
end OriginSale
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
