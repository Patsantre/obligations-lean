import Audit.BookOrderCompactRefundBill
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
variable {S R : Type} (rs : List Refund) (watch : Q → Entry J)
  (pins : S → Stamp) (eqs : R → Equation J) (files : J → Dossier P B)

def expanded : (Q ⊕ S) → Entry (J ⊕ Bool)
  | .inl q => ⟨.inl (watch q).file,(watch q).debt,(watch q).time,(watch q).part⟩
  | .inr s => ⟨.inr (pins s).value,(pins s).debt,(pins s).time,(pins s).part⟩

theorem expanded_exact (f : J → Amounts) (a : State) :
    matchesState (expanded watch pins) (reports f) a ↔
    matchesState watch f a ∧ ∀ s, states (pins s) a := by
  have bit (b : Bool) : (if b then 1 else 0) = 1 ↔ b = true := by cases b <;> decide
  constructor
  · intro h
    refine ⟨fun q => h (.inl q),?_⟩
    intro s i l u
    exact (h (.inr s) i ⟨l,u⟩).trans (bit (pins s).value)
  rintro ⟨h,k⟩ (q|s) i m
  · exact h q i m
  exact (k s i m.1 m.2).trans (bit _).symm

def pinned (docs : J → List (Voucher P)) (a : State) :=
  alignedEvents rs watch a docs ∧ ∀ s, states (pins s) a

theorem pinned_iff (vs : J → List (Voucher P)) :
    (∃ a, pinned rs watch pins vs a) ↔
    ∀ q r, agreesAt rs (entryFor rs (expanded watch pins))
      (reports (reports (fun j => answer (vs j)))) q r := by
  rw [← flow_iff]
  simp only [pinned,alignedEvents,events_exact,expanded_exact,faithful_iff]
  apply exists_congr
  intro a
  exact ⟨fun ⟨⟨c,b,h⟩,s⟩ => ⟨c,⟨h,s⟩,b⟩,fun ⟨c,⟨h,s⟩,b⟩ => ⟨⟨c,b,h⟩,s⟩⟩

abbrev Query (rs : List Refund) (Q S R : Type) := Request rs (Q ⊕ S) R
def users : Tags rs (Q ⊕ S) → List J
  | .inl (.inl q) => [(watch q).file]
  | _ => []

def reads : Query rs Q S R → List J
  | .inl p => users rs watch p.1 ++ users rs watch p.2
  | .inr r => depends (eqs r)

def testPin : Query rs Q S R → (J → Amounts) → Bool
  | .inl p => fun f => compareRows rs (entryFor rs (expanded watch pins))
     (reports (reports f)) p.1 p.2
  | .inr r => check (eqs r)

theorem readAt (k : Tags rs (Q ⊕ S)) (f g : J → Amounts)
    (h : agreesOn (users rs watch k) f g) :
    reports (reports f) (entryFor rs (expanded watch pins) k).file =
    reports (reports g) (entryFor rs (expanded watch pins) k).file := by
  rcases k with (q|s)|p
  · exact h _ (.head _)
  · rfl
  rfl

theorem pinLocal : supported (fun q g => testPin rs watch pins eqs q g = true)
    (reads (S := S) rs watch eqs) := by
  intro p
  cases p with
  | inl p =>
    intro x y h
    have l := readAt rs watch pins p.1 x y (fun _ m => h _ (List.mem_append_of_mem_left _ m))
    have r := readAt rs watch pins p.2 x y (fun _ m => h _ (List.mem_append_of_mem_right _ m))
    simp only [testPin,compare_exact,agreesAt,paid,l,r]
    exact id
  | inr q => exact check_local (eqs q)

end Refunds
end History
end Obligations.Audit.FiniteConsistency
