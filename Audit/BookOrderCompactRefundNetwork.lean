import Audit.BookOrderCompactRefundCheck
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

variable {R : Type} (rs : List Refund) (watch : Q → Entry J)
  (eqs : R → Equation J) (files : J → Dossier P B)

def reconciled := sound rs ∧ ∃ vs : J → List (Voucher P),
  (∀ j, realizations (files j) (vs j)) ∧ (∃ a, alignedEvents rs watch a vs) ∧
  ∀ r, check (eqs r) (fun j => answer (vs j)) = true

theorem conservative : reconciled [] watch eqs files ↔ network watch eqs files := by
  simp only [reconciled,network,noRefunds,sound]
  simp

theorem reconcile_exact :
    reconciled rs watch eqs files ↔ sound rs ∧
    unified files (fun p g => testOne rs watch eqs p g = true) := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨vs,k,h,g⟩
    refine ⟨vs,k,?_⟩
    rintro (p|r)
    · exact (compare_exact ..).mpr ((consistentEvents ..).mp h p.1 p.2)
    exact g r
  rintro ⟨vs,k,h⟩
  refine ⟨vs,k,(consistentEvents ..).mpr ?_,fun r => h (.inr r)⟩
  intro q r
  exact (compare_exact rs (entryFor rs watch) (reports (fun j => answer (vs j))) q r).mp
    (h (.inl (q,r)))

def enumerateRefs : (xs : List Refund) → List {x // x ∈ xs}
  | [] => []
  | x :: xs => ⟨x,.head _⟩ :: (enumerateRefs xs).map fun y => ⟨y.val,.tail _ y.property⟩

theorem allRefs (x : {x // x ∈ rs}) : x ∈ enumerateRefs rs := by
  rcases x with ⟨x,m⟩
  induction rs with
  | nil => contradiction
  | cons y ys ih =>
    rw [enumerateRefs]
    rcases List.mem_cons.mp m with rfl|e
    · exact .head _
    exact .tail _ (List.mem_map.mpr ⟨_,ih e,rfl⟩)

def tags (qs : List Q) : List (Tags rs Q) :=
  qs.map Sum.inl ++ (enumerateRefs rs).bind fun x => [.inr (x,true),.inr (x,false)]

theorem tagCover (qs : List Q) (cq : ∀ q, q ∈ qs) (t : Tags rs Q) : t ∈ tags rs qs := by
  rcases t with q|⟨x,b⟩
  · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (cq q))
  apply List.mem_append_of_mem_right
  exact (Consistency.Composition.member_bind ..).mpr ⟨x,allRefs _ x,by cases b <;> simp⟩

variable [DecidableEq J]
def audit (ids : List J) (ts : List (Request rs Q R)) :=
  inspectReturns rs && inspect files (required rs watch eqs) (testOne rs watch eqs) ids ts

theorem allChecks105 :
    reconciled rs watch eqs files ↔ ∀ ids ts, audit rs watch eqs files ids ts = true := by
  rw [reconcile_exact,all105 _ _ _ (localTest rs watch eqs)]
  simp only [audit,Bool.and_eq_true,inspectReturns_exact]
  exact ⟨fun h i t => ⟨h.1,h.2 i t⟩,fun h => ⟨(h [] []).1,fun i t => (h i t).2⟩⟩

def full (ids : List J) (qs : List Q) (es : List R) :=
  audit rs watch eqs files ids (tests (tags rs qs) es)

theorem full105 (ids : List J) (qs : List Q) (es : List R)
    (cj : ∀ j, j ∈ ids) (cq : ∀ q, q ∈ qs) (ce : ∀ r, r ∈ es) :
    full rs watch eqs files ids qs es = true ↔ reconciled rs watch eqs files := by
  constructor
  · intro h
    obtain ⟨ok,run⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨vs,k,g⟩ := (inspect105 _ _ _ (localTest rs watch eqs) ids (tests (tags rs qs) es)).mp run
    exact (reconcile_exact ..).mpr ⟨(inspectReturns_exact ..).mp ok,vs,
      fun j => k j (List.mem_append_of_mem_left _ (cj j)),
      fun x => g x (coversTests _ _ (tagCover _ _ cq) ce x)⟩
  exact fun h => (allChecks105 ..).mp h ids (tests (tags rs qs) es)

end Refunds
end History
end Obligations.Audit.FiniteConsistency
