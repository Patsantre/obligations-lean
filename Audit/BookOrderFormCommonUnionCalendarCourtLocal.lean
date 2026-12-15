import Audit.BookOrderFormCommonUnionCalendarCourtFlags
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
variable (d : DebtId) (f g : Early)
def agreeOn (ls : List Lot) := ∀ x ∈ ls, f d x.id = g d x.id

theorem filters (ls : List Lot) (h : agreeOn d f g ls) (t : Moment) :
    firstLots d f t ls = firstLots d g t ls ∧ lastLots d f t ls = lastLots d g t ls := by
  constructor <;> apply filter_agrees <;> intro x m <;> simp only [precedes,includeAt,h x m]

theorem sameProceeds (b : Balances) (ls : List Lot) (h : agreeOn d f g ls) :
    Vouchers.proceeds (P := P) d f b ls = Vouchers.proceeds d g b ls := by
  induction ls generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [Vouchers.proceeds,Vouchers.proceeds,h x (.head _)]
    dsimp only
    rw [ih _ (fun y m => h y (.tail _ m))]

theorem sameSchedule (v : Input P) (t : Parsed P) (h : agreeOn v.debt f g t.data.lots) :
    Vouchers.schedule f v t = Vouchers.schedule g v t := by
  obtain ⟨a,b⟩ := filters _ _ _ _ h v.deal.effective
  simp only [Vouchers.schedule,a,b]
  congr 1 <;> apply sameProceeds <;> intro x m <;> exact h x (List.mem_filter.mp m).1

theorem sameOrder (v : Input P) (ls : List Lot) (h : agreeOn v.debt f g ls) :
    orderFor f v ls = orderFor g v ls := by
  obtain ⟨a,b⟩ := filters _ _ _ _ h v.deal.effective
  rw [orderFor,orderFor,a,b]
  have e : ls.map (orientLot f v) = ls.map (orientLot g v) := by
    clear a b
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,ih (fun y m => h y (.tail _ m))]
      simp only [orientLot,precedes,includeAt,h x (.head _)]
  rw [e]

variable (ar : Archive P) (x : Loaded P B)
theorem stillSupported (r : Request P B) (ok : supported rows ar r f x)
    (h : agreeOn (debtOf x.packet.p) f g x.summary.lots) : supported rows ar r g x := by
  obtain ⟨⟨form,look,input⟩,src⟩ := ok
  obtain ⟨desc,readOK,rest⟩ := (grounds_exact ..).mpr input
  obtain ⟨n,a,b,computed,pre,post,test⟩ := (FromForm.read_exact ..).mp readOK
  have e := (filters _ _ _ _ h x.packet.transfer.effective).1
  change x.summary.lots.filter (includeAt x.packet.transfer.effective (timing x.packet f)) =
    x.summary.lots.filter (includeAt x.packet.transfer.effective (timing x.packet g)) at e
  obtain ⟨comp,dueAt⟩ := (compute_exact ..).mp computed
  refine ⟨⟨form,look,(grounds_exact ..).mp ⟨desc,(FromForm.read_exact ..).mpr
    ⟨n,a,b,(compute_exact ..).mpr ⟨comp,?_⟩,pre,post,?_⟩,rest⟩⟩,
    src.paymentIn,?_,src.bankIn,src.courtIn,src.amountIn⟩
  · simpa only [groupedAt,initial,portionAt,e] using dueAt
  · have eq := congrArg (fun ls => (Intake.account x.packet.p x.packet.cut
        (splitAll (Summary.pool x.packet.p x.summary) ls) x.packet.transfer x.packet.deal).isSome) e
    dsimp only at eq
    simpa only [Bool.and_eq_true,decide_eq_true_eq,localTest,FromForm.proceeds,rowAt,
      initial,portionAt,eq,e] using test
  · simpa only [rowAt,initial,portionAt,e] using src.saleIn

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
