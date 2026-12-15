import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossSlices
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
namespace Gap
namespace Bundle
namespace Missing
namespace Cross


namespace Packet
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (c : Packet P) (f : Source files → String) (vs : J → List (Voucher P))

def supportedBy (a b : State) :=
  pinned (returns files f js) watch (Refunds.point files f) vs a ∧
  pinned (returns files f js) watch (Refunds.point files f) vs b ∧
  traced (c.frame false) a c.areas ∧ traced (c.frame true) b c.areas ∧
  outstandingAll a c.prior ∧ outstandingAll b c.revised ∧
  unspentAt c.docs c.old a ∧ unspentAt c.docs c.new b ∧
  ∀ d ∈ c.docs, c.new.input.seen.before (date d) = false → ∀ i, inside (scope d) i →
    ¬a (key d) (date d) i ∨ ¬b (key d) (date d) i

theorem protected105 (ok : c.admitted files watch eqs js qs es f) :
    (∀ b, inHistory files f watch js (c.frame b) vs c.areas) ↔
      ∃ a b, supportedBy files watch js c f vs a b := by
  constructor
  · intro h
    obtain ⟨a,g,ta⟩ := h false
    obtain ⟨b,k,tb⟩ := h true
    obtain ⟨xs,cov,left,right,reg,plan,assembled,t⟩ := ok
    have eq : reg = c.reg := ((assembled_exact ..).mp assembled).2
    subst reg
    obtain ⟨x,y,u,v,_⟩ := ((reconstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp t).2.2
    refine ⟨a,b,g,k,ta,tb,?_⟩
    have p := (stage_exact ..).mpr u
    have q := (stage_exact ..).mpr v
    generalize c.areas = areas at ta tb
    simp only [frame,index,demands,baseBook,Bool.false_eq_true,if_false,if_true,p,q] at ta tb
    have l := protectedAll c.kind c.docs c.old _ _ _ a _ left ta
    have r := protectedAll c.kind c.docs c.new _ _ _ b _ right tb
    refine ⟨fun z m => protectedClaim _ _ z _ u.2 m a _ ta,
      fun z m => protectedClaim _ _ z _ v.2 m b _ tb,l,r,?_⟩
    intro d m active i part
    exact (cov d m active).elim (fun w => .inl (l d m w i part))
      (fun w => .inr (r d m w i part))
  rintro ⟨a,b,l,r,x,y,_⟩ flag
  cases flag
  · exact ⟨a,l,x⟩
  exact ⟨b,r,y⟩
end Packet

namespace Family
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


theorem backedFamily (f : Source files → String) :
    joint files watch eqs js qs es cs f ↔
    (∀ i, (cs i).admitted files watch eqs js qs es f) ∧
    (∃ ledger, exactLedger (books cs) ledger) ∧
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∀ i, ∃ a b, Packet.supportedBy files watch js (cs i) f vs a b := by
  unfold joint
  apply and_congr_right
  intro valid
  apply and_congr_right
  intro _
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' fun i => Packet.protected105 _ _ _ _ _ _ _ _ _ (valid i)

end Family

end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
