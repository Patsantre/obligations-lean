import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionVerdict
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

def key : Deed P → DebtId
  | .assign k p .. => (k,p.move.right)
  | .assume a .. | .substitute _ a .. => (a.ref.contract,a.ref.debt)
  | .jointSale j => (j.contract,j.original.move.right)

theorem key_exact (seen : Moment) (ch : ClaimTransfer.Character) (d : Deed P)
    (s : Step P) (p : proven seen ch d s) : s.key = key d := by
  cases d with
  | assign => obtain ⟨_,_,_,_,_,rfl⟩ := p; rfl
  | assume => obtain ⟨_,_,_,_,_,_,rfl⟩ := p; rfl
  | jointSale => obtain ⟨_,_,_,rfl⟩ := p; rfl
  | substitute => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := p; rfl

variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))

def groupFor (c : Card P) : File P :=
  ⟨c,kind (code c.target),docs.filter fun d => decide (key d = code c.target)⟩

theorem grouped (d : Deed P) (c : Card P) :
    d ∈ (groupFor kind docs c).deeds ↔ d ∈ docs ∧ key d = code c.target := by
  simp [groupFor,List.mem_filter]

def indexCards := base old new (detect old new)

def assemble (index : DebtId → Option (Card P)) : Register P :=
  fun k => (index k).map fun c => .sequence (groupFor kind docs c)

def registry := assemble kind docs (lookup (indexCards old new))

def assembled (reg : Register P) :=
  ∃ index, faithful (indexCards old new) [] (docs.map key) index ∧
    ∀ k, reg k = (index k).map (fun c => .sequence (groupFor kind docs c))

def indexed := checkIndex (indexCards old new) [] (docs.map key)

theorem assembled_exact (reg : Register P) :
    assembled old new kind docs reg ↔ indexed old new docs = true ∧ reg = registry old new kind docs := by
  rw [indexed,index_exact]
  constructor
  · rintro ⟨index,h,g⟩
    rw [registry,IdentityCheck.canonical _ _ _ _ h]
    exact ⟨h,funext g⟩
  rintro ⟨h,rfl⟩
  exact ⟨_,h,fun _ => rfl⟩

theorem assigned (reg : Register P) (ok : assembled old new kind docs reg)
    (d : Deed P) (m : d ∈ docs) :
    ∃ c ∈ indexCards old new, code c.target = key d ∧
      reg (key d) = some (.sequence (groupFor kind docs c)) ∧ d ∈ (groupFor kind docs c).deeds := by
  obtain ⟨idx,h,u⟩ := ok
  have a := h.2.2.1 _ (List.mem_map_of_mem key m)
  cases e : idx (key d) with
  | none => rw [e] at a; contradiction
  | some c =>
    obtain ⟨v,k⟩ := h.2.2.2 _ _ e
    exact ⟨c,v,k,by rw [u,e]; rfl,(grouped ..).mpr ⟨m,k.symm⟩⟩

end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
