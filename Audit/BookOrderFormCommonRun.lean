import Audit.BookOrderFormCommonJoint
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

structure Position (P : Type) where
  review : BookFill.Review P
  out : Rival.Report P
  portionId : String
  start : Nat

variable (ids : List I) (cover : ∀ i, i ∈ ids) (positions : I → Position P)
  (extra : List (Offer P)) (face : DebtId → Nat) (docs : List (Voucher P))
  (policy : Policy P)

def evaluate := Vouchers.verify ar.journal rows (fun i => fields (xs i).packet) ids (fun i => (xs i).packet.deal)
    (fun i => (positions i).review) (fun i => (positions i).out) (fun i => (xs i).path)
    (fun i => (positions i).portionId) (fun i => (positions i).start) extra face early docs

def run := (gather rows ar req early ids cover).bind fun data =>
  evaluate rows ar early data ids positions extra face docs

def fits := documented ds policy (fun i => fields (xs i).packet) ids (fun i => (xs i).packet.deal)
    (fun i => (positions i).review) (fun i => (positions i).out) (fun i => (xs i).path)
    (fun i => (positions i).portionId) (fun i => (positions i).start) extra face early docs ∧
  scheduled ds policy (fun i => fields (xs i).packet) ids early

theorem filed_all (ok : builtAll rows ar early xs ds) :
    filed ds policy (fun i => fields (xs i).packet) :=
  fun i => (ok i).filedAt policy ()

theorem aligned_all (ok : builtAll rows ar early xs ds) :
    Rival.aligned ds policy := fun i => (ok i).risk policy ()

theorem evaluate_exact (cover : ∀ i, i ∈ ids) (ok : builtAll rows ar early xs ds) :
    evaluate rows ar early xs ids positions extra face docs = some true ↔
      fits rows ar early xs ds ids positions extra face docs policy :=
  verify105 ds policy (fun i => fields (xs i).packet) ids (fun i => (xs i).packet.deal)
    (fun i => (positions i).review) (fun i => (positions i).out) (fun i => (xs i).path)
    (fun i => (positions i).portionId) (fun i => (positions i).start) extra face early docs
    (filed_all _ _ _ _ _ _ ok) cover (fun i => (ok i).facts.symm) (aligned_all _ _ _ _ _ _ ok)

theorem portfolio105 :
    run rows ar req early ids cover positions extra face docs = some true ↔
      ∃ ys, complete rows ar req early ys ∧ ∃ drafts : I → Draft ar rows,
        builtAll rows ar early ys drafts ∧ certifiedAll drafts (lotKey ys) ∧
        ∀ f, fits rows ar early ys drafts ids positions extra face docs f := by
  rw [run,Option.bind_eq_some]
  constructor
  · rintro ⟨ys,e,pass⟩
    have h := (gather_exact ..).mp e
    obtain ⟨drafts,built,cert⟩ := together _ _ _ _ _ h
    exact ⟨ys,h,drafts,built,cert,fun f => (evaluate_exact _ _ _ _ _ _ _ _ _ _ f cover built).mp pass⟩
  rintro ⟨ys,h,drafts,built,_,all⟩
  exact ⟨ys,(gather_exact ..).mpr h,(evaluate_exact _ _ _ _ _ _ _ _ _ _ _ cover built).mpr
    (all (fun _ => none))⟩

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
