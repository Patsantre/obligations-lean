import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPacket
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

variable [DecidableEq (Source files)] (c : Packet P)
def bindings :=
  match evaluate files watch eqs js qs es c.old c.new c.kind c.docs c.prior c.revised with
  | .ok (some (_,fs)) => fs
  | _ => []

theorem bindings105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) :
    f ∈ bindings files watch eqs js qs es c ↔ c.admitted files watch eqs js qs es f := by
  simp only [admitted,← evaluate105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]
  unfold bindings
  cases h : evaluate files watch eqs js qs es c.old c.new c.kind c.docs c.prior c.revised with
  | error => simp
  | ok o =>
    cases o with
    | none => simp
    | some p =>
      rcases p with ⟨xs,fs⟩
      simp
      constructor
      · exact fun m => ⟨xs,fs,⟨rfl,rfl⟩,m⟩
      rintro ⟨_,_,⟨rfl,rfl⟩,m⟩
      exact m

def allowsName (f : Source files → String) :=
  (bindings files watch eqs js qs es c).any fun g =>
    (sources files js).all fun x => decide (f x = g x)

theorem allowsName105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) :
    allowsName files watch eqs js qs es c f = true ↔ c.admitted files watch eqs js qs es f := by
  rw [← bindings105 _ _ _ _ _ _ _ cj cq ce,allowsName,List.any_eq_true]
  constructor
  · rintro ⟨g,m,h⟩
    have e : f = g := funext fun x => of_decide_eq_true (List.all_eq_true.mp h x (sources_all files js cj x))
    exact e.symm ▸ m
  intro m
  exact ⟨f,m,List.all_eq_true.mpr (fun _ _ => decide_eq_true rfl)⟩

end Packet

namespace Family
variable {I : Type} (cs : I → Packet P) (ids : List I)
def books (k : I × Bool) := (cs k.1).edition k.2
def sides := ids.bind fun i => [(i,false),(i,true)]
def stamps (k : I × Bool) := (cs k.1).rows k.2
theorem sides_all (all : ∀ i, i ∈ ids) (k : I × Bool) : k ∈ sides ids := by
  obtain ⟨i,b⟩ := k
  exact (Consistency.Composition.member_bind ..).mpr ⟨i,all i,by cases b <;> simp⟩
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
