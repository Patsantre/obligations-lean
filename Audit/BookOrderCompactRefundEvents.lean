import Audit.BookOrderCompactRefundFlow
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
variable (rs : List Refund) (watch : Q → Entry J) (f : J → Amounts)

abbrev Tags (rs : List Refund) (Q : Type) := Q ⊕ ({x // x ∈ rs} × Bool)

def entryFor : Tags rs Q → Entry (J ⊕ Bool)
  | .inl q => ⟨.inl (watch q).file,(watch q).debt,(watch q).time,(watch q).part⟩
  | .inr (x,b) => ⟨.inr b,x.val.debt,if b then x.val.start else x.val.stop,x.val.part⟩

def reports : J ⊕ Bool → Amounts
  | .inl j => f j
  | .inr b => fun _ _ _ => if b then 1 else 0

theorem events_exact (a : State) :
    matchesState (entryFor rs watch) (reports f) a ↔ matchesState watch f a ∧ applies rs a := by
  constructor
  · intro h
    refine ⟨fun q => h (.inl q),?_⟩
    intro x m i hit
    let r : {x // x ∈ rs} := ⟨x,m⟩
    exact ⟨(h (.inr (r,true)) i hit.2).mpr rfl,
      fun k => Nat.zero_ne_one ((h (.inr (r,false)) i hit.2).mp k)⟩
  rintro ⟨h,ok⟩ (q|⟨⟨x,m⟩,b⟩) i n
  · exact h q i n
  have pair := ok x m i ⟨rfl,n⟩
  cases b
  · exact iff_of_false pair.2 Nat.zero_ne_one
  exact iff_of_true pair.1 rfl

def alignedEvents (a : State) (docs : J → List (Voucher P)) :=
  continues rs a ∧ applies rs a ∧ faithful watch docs a

theorem consistentEvents (docs : J → List (Voucher P)) :
    (∃ a, alignedEvents rs watch a docs) ↔
      ∀ q r, agreesAt rs (entryFor rs watch) (reports (fun j => answer (docs j))) q r := by
  rw [← flow_iff]
  simp only [alignedEvents,events_exact,faithful_iff]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

theorem noRefunds (docs : J → List (Voucher P)) :
    (∃ a, alignedEvents [] watch a docs) ↔ ∃ dates, faithful watch docs (recorded dates) := by
  constructor
  · rintro ⟨a,flow,_,h⟩
    have inc : increasing a := fun d s t i k => flow d i s t ⟨k,by simp⟩
    obtain ⟨ds,rfl⟩ := dates_exist a inc
    exact ⟨ds,h⟩
  rintro ⟨ds,h⟩
  exact ⟨_,fun d i s t k => dated ds d s t i k.1,by simp [applies],h⟩

end Refunds
end History
end Obligations.Audit.FiniteConsistency
