import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossNames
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


namespace Family
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


def joint (f : Source files → String) :=
  (∀ i, (cs i).admitted files watch eqs js qs es f) ∧
  (∃ ledger, exactLedger (books cs) ledger) ∧
  ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
    (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
    ∀ i b, inHistory files f watch js ((cs i).frame b) vs (cs i).areas

def search :=
  if compatible (books cs) (sides ids) then
    (Packet.bindings files watch eqs js qs es (cs start)).filter fun f =>
      (ids.all fun i => Packet.allowsName files watch eqs js qs es (cs i) f) &&
      Posting.batch files f watch eqs js qs es (stamps cs) (sides ids)
  else []

theorem search105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (all : ∀ i, i ∈ ids) (f : Source files → String) :
    f ∈ search files watch eqs js qs es cs ids start ↔ joint files watch eqs js qs es cs f := by
  have full := sides_all ids all
  have led := compatible_exact (books cs) _ full
  have pins := Posting.batch105 files f watch eqs js qs es (stamps cs) (sides ids)
    cj cq ce full (start,false)
  constructor
  · intro m
    unfold search at m
    split at m
    · rename_i ok
      obtain ⟨_,h⟩ := List.mem_filter.mp m
      obtain ⟨names,test⟩ := (Bool.and_eq_true ..).mp h
      have valid := fun i => (Packet.allowsName105 files watch eqs js qs es (cs i) cj cq ce f).mp
        (List.all_eq_true.mp names i (all i))
      obtain ⟨_,vs,p,t,g⟩ := pins.mp test
      exact ⟨valid,led.mp ok,vs,p,t,fun i b =>
        ((cs i).history _ _ _ _ _ _ _ (valid i) b vs).mp (g (i,b))⟩
    cases m
  rintro ⟨valid,L,vs,p,t,g⟩
  rw [search,if_pos (led.mpr L)]
  obtain ⟨_,_,_,_,_,_,_,good,_⟩ := (cs start).prepared _ _ _ _ _ _ _ (valid start)
  refine List.mem_filter.mpr ⟨(Packet.bindings105 _ _ _ _ _ _ _ cj cq ce f).mpr (valid start),
    (Bool.and_eq_true ..).mpr ⟨List.all_eq_true.mpr (fun i _ =>
      (Packet.allowsName105 _ _ _ _ _ _ _ cj cq ce f).mpr (valid i)),pins.mpr ⟨good,vs,p,t,?_⟩⟩⟩
  rintro ⟨i,b⟩
  exact ((cs i).history _ _ _ _ _ _ _ (valid i) b vs).mpr (g i b)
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
