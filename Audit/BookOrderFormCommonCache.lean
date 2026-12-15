import Audit.BookOrderFormCommonConflict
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
variable (ar : Archive P) (req : I → Request P B) (early : Early)
  (xs : I → Loaded P B) (ds : I → Draft ar rows)

variable (ids : List I) (cover : ∀ i, i ∈ ids) (positions : I → Position P)
  (extra : List (Offer P)) (face : DebtId → Nat) (docs : List (Voucher P))
  (policy : Policy P)

variable [DecidableEq I]

def remember {X : Type _} (f : I → X) : List I → I → X
  | [] => f
  | i :: rest =>
    let value := f i
    let tail := remember f rest
    fun j => if j = i then value else tail j

theorem remember_eq {X : Type _} (f : I → X) (all : List I) : remember f all = f := by
  induction all with
  | nil => rfl
  | cons i rest ih => funext j; simp only [remember,ih]; split <;> simp_all

def unpack (get : I → Option (Loaded P B)) : Option (I → Loaded P B) :=
  if h : ids.all (fun i => (get i).isSome) = true then
    some (fun i => (get i).get ((List.all_eq_true.mp h) i (cover i)))
  else none

def cached := unpack ids cover (remember (fun i => fetch rows ar (req i) early) ids)

theorem cached_eq : cached rows ar req early ids cover = gather rows ar req early ids cover := by
  unfold cached
  rw [remember_eq]
  rfl

def check := (cached rows ar req early ids cover).bind fun ys =>
  evaluate rows ar early ys ids positions extra face docs

theorem check_eq : check rows ar req early ids cover positions extra face docs =
    run rows ar req early ids cover positions extra face docs := by
  rw [check,cached_eq,run]

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
