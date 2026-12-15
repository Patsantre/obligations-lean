import Audit.BookOrderFormCommonUnionCalendarCourtCompletions
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered
variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)

variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P))

def realizable (vs : List (Voucher P)) : Prop := ∃ e ys, original rows sources req e ys ∧
  ∃ a, (∀ i, Includes (readFile (courts i) (parts i)) a) ∧
    validIn rows req e ys ids positions extra face vs a
local notation "okFor" => realizable rows courts parts req ids positions extra face

theorem mustFit (h : okFor docs) : clean face docs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := h
  exact (all (fun _ => none)).1.2.2.2.2.1.1

variable (ms : List (Marked P))
def completions := (expandAll (fill face) ms).filter fun vs =>
  decide (automatic rows courts parts req ids cover positions extra face vs = some true)

theorem completions105 :
    docs ∈ completions rows courts parts req ids cover positions extra face ms ↔
      aligned compatible ms docs ∧ okFor docs := by
  rw [completions,List.mem_filter,decide_eq_true_eq,automatic105,
    expands _ _ _ (fill_exact face)]
  constructor
  · exact fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩
  rintro ⟨a,h⟩
  exact ⟨⟨a,fun v m => ((mustFit rows courts parts req ids positions extra face docs h).1 v m).2.1⟩,h⟩

variable (ss : List (Sketch P)) (debt : DebtId) (time : Moment) (area : Subsidiary.Portion)
def totals := OrderAudit.distinct ((expandAll variants ss).bind fun rs =>
  (values rows courts parts req ids cover positions extra face rs debt time area).getD [])

theorem totals105 (n : Nat) :
    n ∈ totals rows courts parts req ids cover positions extra face ss debt time area ↔
      ∃ vs : List (Voucher P), aligned agrees ss (vs.map Voucher.ref) ∧ okFor vs ∧
        Vouchers.Distribution.amountAt debt time area vs = n := by
  have mem (x : Option (List Nat)) : n ∈ x.getD [] ↔ ∃ ns, x = some ns ∧ n ∈ ns := by
    cases x <;> simp [Option.getD]
  simp only [totals,OrderAudit.member,Composition.member_bind,mem,values105,
    expands _ _ _ variants_exact]
  constructor
  · rintro ⟨_,⟨h,_⟩,e,ys,own,a,inc,vs,rfl,good,m⟩
    exact ⟨vs,h,⟨e,ys,own,a,inc,good⟩,m⟩
  rintro ⟨vs,h,ok,m⟩
  have c := mustFit rows courts parts req ids positions extra face vs ok
  obtain ⟨e,ys,own,a,inc,good⟩ := ok
  refine ⟨_,⟨h,?_⟩,e,ys,own,a,inc,vs,rfl,good,m⟩
  intro r k
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp k
  exact (c.1 v j).1

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
