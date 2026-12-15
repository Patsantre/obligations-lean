import Audit.BookOrderFormCommonUnionCalendarCourtPartial
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 160000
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

abbrev Amounts := DebtId → Moment → Subsidiary.Portion → Nat
def answer (vs : List (Voucher P)) : Amounts :=
  fun d t p => Vouchers.Distribution.amountAt d t p vs

theorem normalizedAnswers (cover : ∀ i, i ∈ ids) (h : okFor docs) :
    okFor (Vouchers.Distribution.canonical face docs) ∧ answer (Vouchers.Distribution.canonical face docs) = answer docs := by
  obtain ⟨e,ys,own,a,inc,good⟩ := h
  obtain ⟨all,ds,built,_,ok⟩ := good
  let f : Policy P := fun _ => none
  obtain ⟨pass,order⟩ := ok f
  obtain ⟨m,eq,_⟩ := represents ds f (fun i => fields (ys i).packet) ids
    (fun i => (ys i).packet.deal) (fun i => (positions i).review)
    (fun i => (positions i).out) (fun i => (ys i).path)
    (fun i => (positions i).portionId) (fun i => (positions i).start) extra face e docs
    (filed_all _ _ _ _ _ _ built) cover (fun i => (built i).facts.symm)
    (aligned_all _ _ _ _ _ _ built) pass order
  refine ⟨⟨e,ys,own,a,inc,(valid_exact _ _ _ _ _ _ _ _ _ _ cover).mpr
    ⟨all,of_decide_eq_true (List.mem_filter.mp m).2⟩⟩,?_⟩
  funext d t p
  exact volume_eq _ _ (eq d t) p

variable (ss : List (Sketch P))
def witnesses := ((expandAll variants ss).bind (layouts face)).filter fun vs =>
  decide (automatic rows courts parts req ids cover positions extra face vs = some true)

theorem joint105 (target : Amounts) :
    target ∈ (witnesses rows courts parts req ids cover positions extra face ss).map answer ↔
      ∃ vs : List (Voucher P), aligned agrees ss (vs.map Voucher.ref) ∧ okFor vs ∧ answer vs = target := by
  rw [List.mem_map]
  constructor
  · rintro ⟨vs,m,rfl⟩
    obtain ⟨ls,h⟩ := List.mem_filter.mp m
    obtain ⟨rs,k,n⟩ := (Composition.member_bind ..).mp ls
    refine ⟨vs,?_,(automatic105 ..).mp (of_decide_eq_true h),rfl⟩
    rw [outputs face vs rs n]
    exact ((expands _ _ _ variants_exact ..).mp k).1
  rintro ⟨vs,h,ok,rfl⟩
  have c := mustFit rows courts parts req ids positions extra face vs ok
  obtain ⟨valid,eq⟩ := normalizedAnswers rows courts parts req ids positions extra face vs cover ok
  refine ⟨_,List.mem_filter.mpr ⟨?_,decide_eq_true ((automatic105 ..).mpr valid)⟩,eq⟩
  refine (Composition.member_bind ..).mpr ⟨_,(expands _ _ _ variants_exact ..).mpr
    ⟨h,?_⟩,generated face vs c.1⟩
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
