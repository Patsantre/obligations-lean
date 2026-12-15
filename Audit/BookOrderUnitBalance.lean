import Audit.BookOrderUnitLedger
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices
open Rival
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)
open Subsidiary (Portion)
variable (paid : Settlements)
local notation "book" => allOffers vs ids gs outs start extra

open PortionPartitionConsistency

theorem on_piece (xs : List (Offer P)) (x : Offer P) (ok : honors (owner xs) x)
    (ps : List Portion) :
    let p := Portion.mk x.lo x.hi
    live xs x.debt x.title ps p + p.covered ps = x.hi - x.lo := by
  dsimp only
  rw [live_exact,covered_exact]
  dsimp only
  have count (n : Nat) (le : n ≤ x.hi-x.lo) :
      unitSum (fun u => if unspent xs x.debt x.title ps u then 1 else 0) x.lo n +
      unitSum (fun u => if ps.any (·.has u) then 1 else 0) x.lo n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unitSum,unitSum,Nat.add_add_add_comm,ih (by omega)]
      have step (u : Nat) (h : active x.debt u x) :
          (if unspent xs x.debt x.title ps u then 1 else 0) +
            (if ps.any (·.has u) then 1 else 0) = 1 := by
        by_cases e : touched ps u = true
        · unfold touched at e
          simp [unspent,ok u h,touched,e]
        have no := Bool.eq_false_iff.mpr e
        unfold touched at no
        simp [unspent,ok u h,touched,no]
      rw [step _ ⟨rfl,by omega,by omega⟩]
  exact count _ (Nat.le_refl _)

def reconciledUnits :=
  ∀ i, let x := main vs outs start i
    let p := Portion.mk x.lo x.hi
    p.covered (prior paid x.debt x.title.time) = 0 ∧
    p.covered (throughDate paid x.debt (vs i).cut) = (outs i).discharged ∧
    live book x.debt x.title (throughDate paid x.debt (vs i).cut) p = (paths i).amount

theorem recorded (cover : ∀ i, i ∈ ids)
    (ok : matchesLedger ds policy vs ids gs reviews outs paths portionId start extra face paid) :
    reconciledUnits vs ids gs outs paths start extra paid ∧
      ∀ d t p, let ps := throughDate paid d t
        addUp (fun s => live book d s ps p) (titles book) + p.covered ps +
          free book d ps p = p.hi - p.lo := by
  obtain ⟨⟨whole,_⟩,fit,checked⟩ := ok
  obtain ⟨_,_,_,_,_,f,auth,complete,honor⟩ := fit
  have eq := canonical _ _ auth
  subst f
  refine ⟨?_,fun d t p => paid_once book d (throughDate paid d t) complete p⟩
  intro i
  let x := main vs outs start i
  have wins := (honor x (List.mem_map_of_mem (main vs outs start) (cover i))).2
  have before := on_piece book x wins (prior paid x.debt x.title.time)
  have after := on_piece book x wins (throughDate paid x.debt (vs i).cut)
  obtain ⟨_,early,late⟩ := checked i
  have result := whole.2.1 i
  obtain ⟨left,sum⟩ := Rival.amounts _ _ result (whole.2.2.2 i)
  obtain ⟨_,_,_,_,_,ag,_⟩ := result
  rw [← ag.1] at sum
  have len : x.hi - x.lo = (outs i).risk.earlier.units := Nat.add_sub_cancel_left _ _
  dsimp only at before after
  rw [len,early] at before
  rw [len,late] at after
  exact ⟨Nat.add_left_cancel (before.trans (Nat.add_zero _).symm),
    Nat.add_left_cancel (after.trans sum.symm),late.trans left⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
