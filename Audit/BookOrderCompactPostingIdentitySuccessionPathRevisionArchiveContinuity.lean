import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveBridge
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))
variable (prior revised : List (Demand P))
local notation "beforeBook" => expanded kind docs old
local notation "afterBook" => expanded kind docs new
local notation "derivedReg" => registry old new kind docs

variable (z : Snapshot P) (qs' : List (Demand P))
def continuous := ∀ q ∈ qs', ∃ c ∈ obligations z, c.target = q.span.target ∧
  ∃ a b, possible q.span.cut z.input.seen (groupFor kind docs c) a ∧
    authorized q (byPath (groupFor kind docs c) a) ∧
    possible z.input.seen z.input.seen (groupFor kind docs c) b ∧
    Valid c z.input.seen (kind (code c.target)) a
      (interval q.span.cut z.input.seen (groupFor kind docs c)) b

theorem continuity (reg : Register P)
    (link : ∀ c ∈ obligations z, reg (code c.target) = some (.sequence (groupFor kind docs c)))
    (h : histories kind docs z)
    (v : validBook (normalize reg) z qs') : continuous kind docs z qs' := by
  obtain ⟨_,_,all⟩ := h
  obtain ⟨_,_,claims⟩ := v
  intro q m
  have ok := claims q m
  obtain ⟨_,frame,_,_,u,e,_⟩ := ok.1
  have file := link _ u
  rw [e] at file
  obtain ⟨le,_,_,_,_,_,⟨a,p,k⟩,_⟩ := (normalized_exact reg z _ q _ file).mp ok
  obtain ⟨⟨b,t⟩,_⟩ := all _ u
  exact ⟨_,u,e,a,b,p,k,t,((extendHistory _ _ _ _ le a b p).mp t).2⟩

theorem continuity105 (f : Source files → String) (xs : List Adjustment)
    (ok : complete files watch eqs js qs es old new kind docs prior revised f xs) :
    continuous kind docs old prior ∧ continuous kind docs new revised := by
  obtain ⟨_,k,l,reg,plan,h,t⟩ := ok
  have w := ((reconstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp t).2.2
  obtain ⟨_,_,⟨_,u⟩,⟨_,v⟩,⟨d,_⟩,_⟩ := w
  exact ⟨continuity _ _ _ _ _ (oldFile _ _ _ _ _ h) k u,
    continuity _ _ _ _ _ (newFile _ _ _ _ _ h d) l v⟩

end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
