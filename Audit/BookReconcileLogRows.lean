import Audit.BookTransferLogConflict
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def filtered (ys : List Refund) (t : Moment) :=
  ys.filter fun a => byTime a.2.atTime t && a.2.amount > 0

def collect {K V : Type} [DecidableEq K] [DecidableEq V] (ys seen : List (K × V)) : Except Issue (List (K × V)) := do
  let mut unique := seen
  for (id,v) in ys do
    if let some old := unique.lookup id then
      if old != v then throw .conflictingEvidence
    else unique := (id,v) :: unique
  return unique.reverse

theorem rows (ys : List Refund) (t : Moment) :
    restorationRows ys t = collect (filtered ys t) [] := by rfl

theorem step (a : Refund) (ys seen : List Refund) :
    collect (a::ys) seen =
      match seen.lookup a.1 with
      | some prev => if prev = a.2 then collect ys seen else .error .conflictingEvidence
      | none => collect ys (a::seen) := by
  obtain ⟨k,v⟩ := a
  cases hk : seen.lookup k <;> simp [collect,hk] <;> first | split <;> rfl | rfl

theorem selected (a : Refund) (ys : List Refund) (t : Moment) :
    a ∈ filtered ys t ↔ a ∈ ys ∧ through a.2.atTime t ∧ 0 < a.2.amount := by
  simp [filtered,byTime,through,List.mem_filter]

end Obligations.Audit.BookReconcileLog
