import Audit.BookOrderFormCommonUnionCalendarCourtMonotone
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

local notation "okFor" => realizable rows courts parts req ids positions extra face
open Vouchers.Distribution

variable (versions : List (List (Marked P)))
def alternatives := versions.bind (completions rows courts parts req ids cover positions extra face)
def observed (vs : List (Voucher P)) :=
  (∃ ms ∈ versions, aligned compatible ms vs) ∧ okFor vs

theorem alternatives105 :
    docs ∈ alternatives rows courts parts req ids cover positions extra face versions ↔
      observed rows courts parts req ids positions extra face versions docs := by
  simp only [alternatives,Composition.member_bind,completions105,observed]
  constructor
  · rintro ⟨ms,k,h,ok⟩
    exact ⟨⟨ms,k,h⟩,ok⟩
  rintro ⟨⟨ms,k,h⟩,ok⟩
  exact ⟨ms,k,h,ok⟩

structure Reading where
  debt : DebtId
  time : Moment
  portion : Subsidiary.Portion
  amount : Nat

def matchesAll (vs : List (Voucher P)) (qs : List Reading) :=
  qs.all fun q => decide (answer vs q.debt q.time q.portion = q.amount)

def matching (qs : List Reading) :=
  (alternatives rows courts parts req ids cover positions extra face versions).filter
    (fun vs => matchesAll vs qs)

theorem matching105 (qs : List Reading) :
    docs ∈ matching rows courts parts req ids cover positions extra face versions qs ↔
      observed rows courts parts req ids positions extra face versions docs ∧
        ∀ q ∈ qs, answer docs q.debt q.time q.portion = q.amount := by
  simp only [matching,List.mem_filter,alternatives105,matchesAll,List.all_eq_true,decide_eq_true_eq]

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
