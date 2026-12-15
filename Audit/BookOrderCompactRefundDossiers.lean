import Audit.BookOrderCompactRefundJoint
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
namespace Refunds

variable (files : J → Dossier P B)
abbrev Source := (j : J) × (files j).Index
variable (identify : Source files → String)

def billKey (x : Source files) : DebtId :=
  (((files x.1).req x.2).second.contract,identify x)

def historyOf (x : Source files) :=
  let r := (files x.1).req x.2
  fromCash r.exchange.receipt (billKey files identify x) (already (w := r.group))

def point (p : Source files × Bool) :=
  let r := (files p.1.1).req p.1.2
  allocation (billKey files identify p.1) r.exchange
    (if p.2 then r.exchange.order.asOf else r.second.cut.day)

def sources (js : List J) : List (Source files) :=
  js.bind fun j => (files j).ids.map fun i => ⟨j,i⟩

theorem sources_all (js : List J) (cover : ∀ j, j ∈ js) (x : Source files) :
    x ∈ sources files js := by
  rcases x with ⟨j,i⟩
  exact (Consistency.Composition.member_bind ..).mpr
    ⟨j,cover j,List.mem_map.mpr ⟨i,(files j).cover i,rfl⟩⟩

def stamps (js : List J) := (sources files js).bind fun x => [(x,false),(x,true)]

theorem stamps_all (js : List J) (cover : ∀ j, j ∈ js) (p : Source files × Bool) :
    p ∈ stamps files js := by
  rcases p with ⟨x,b⟩
  exact (Consistency.Composition.member_bind ..).mpr ⟨x,sources_all _ _ cover _,by cases b <;> simp⟩

def returns (js : List J) := (sources files js).bind (historyOf files identify)

theorem included (js : List J) (cover : ∀ j, j ∈ js) (x : Source files)
    (r : Refund) (h : r ∈ historyOf files identify x) : r ∈ returns files identify js :=
  (Consistency.Composition.member_bind ..).mpr ⟨x,sources_all _ _ cover _,h⟩

variable {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J]
def verify (js : List J) (qs : List Q) (es : List R) :=
  entire (returns files identify js) watch (point files identify) eqs files js qs (stamps files js) es

theorem verify105 (js : List J) (qs : List Q) (es : List R)
    (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ r, r ∈ es) :
    verify files identify watch eqs js qs es = true ↔
      joint (returns files identify js) watch (point files identify) eqs files :=
  entire105 _ _ _ _ _ _ _ _ _ cj cq (stamps_all _ _ cj) ce

end Refunds
end History
end Obligations.Audit.FiniteConsistency
