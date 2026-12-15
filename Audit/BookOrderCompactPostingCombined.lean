import Audit.BookOrderCompactPostingSurvey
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

abbrev Member (ss : List Stamp) := {s // s ∈ ss}

def members : (ss : List Stamp) → List (Member ss)
  | [] => []
  | x :: xs => ⟨x,.head _⟩ :: (members xs).map fun y => ⟨y.val,.tail _ y.property⟩

theorem memberAll (ss : List Stamp) (s : Member ss) : s ∈ members ss := by
  rcases s with ⟨s,m⟩
  induction ss with
  | nil => contradiction
  | cons x xs ih =>
    rw [members]
    rcases List.mem_cons.mp m with rfl|e
    · exact .head _
    exact .tail _ (List.mem_map.mpr ⟨_,ih e,rfl⟩)

variable (files : J → Dossier P B) (identify : Source files → String)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

def combined (ss : List Stamp) : ((Source files × Bool) ⊕ Member ss) → Stamp
  | .inl p => point files identify p
  | .inr p => p.val

def allStamps (ss : List Stamp) : List ((Source files × Bool) ⊕ Member ss) :=
  (stamps files js).map Sum.inl ++ (members ss).map Sum.inr

def inspectBook (ss : List Stamp) :=
  entire (returns files identify js) watch (combined files identify ss) eqs files
    js qs (allStamps files js ss) es

def coherent (a : State) :=
  ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
    pinned (returns files identify js) watch (point files identify) vs a ∧
    ∀ r, check (eqs r) (fun j => answer (vs j)) = true

theorem inspect_exact (ss : List Stamp) (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs)
    (ce : ∀ r, r ∈ es) :
    inspectBook files identify watch eqs js qs es ss = true ↔
      sound (returns files identify js) ∧
      ∃ a, coherent files identify watch eqs js a ∧ confirmed a ss := by
  have all (p : (Source files × Bool) ⊕ Member ss) : p ∈ allStamps files js ss := by
    cases p with
    | inl x => exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (stamps_all _ _ cj x))
    | inr x => exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ (memberAll _ x))
  rw [inspectBook,entire105 _ _ _ _ _ _ _ _ _ cj cq all ce]
  constructor
  · rintro ⟨ok,vs,h,⟨a,hist,k⟩,g⟩
    exact ⟨ok,a,⟨vs,h,⟨hist,fun x => k (.inl x)⟩,g⟩,fun s m => k (.inr ⟨s,m⟩)⟩
  rintro ⟨ok,a,⟨vs,h,⟨hist,k⟩,g⟩,c⟩
  refine ⟨ok,vs,h,⟨a,hist,?_⟩,g⟩
  rintro (x|x)
  · exact k x
  exact c x.val x.property

end Posting
end History
end Obligations.Audit.FiniteConsistency
