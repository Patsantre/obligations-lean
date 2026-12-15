import Audit.BookLoss

namespace Obligations.Audit.BookLoss
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
open BookSanctions
variable (q : BookSanctions.Case K P) (ok : valid q)

structure Limit (K : Type) where
  statute : StatutoryMeasure K
  clause : CapClause K
  ceiling : Nat
  adhesion : Bool
  consumer : Bool
  intent : Bool

variable (u : Limit K)

def restricted : File K P :=
  let f := BookSanctions.file q
  {f with limitTerms := some ⟨f.ref,some u.statute,some u.clause⟩}

def assessment : Assessment (LiabilityCapConsistency.History K P) Unit :=
  ⟨⟨restricted q u,u.statute,u.clause,u.ceiling,u.adhesion,u.consumer,u.intent⟩,
    q.interest.cut,q.interest.knownThrough,()⟩

def ready := (LiabilityCapConsistency.model K P).admissible (assessment q u)

def valuation := (restricted q u).assessLoss q.interest.history.restored
  q.interest.cut q.interest.knownThrough

theorem untouched (keep : u.statute.actualOnly = false) :
    valuation q u = .ok q.interest.history.loss := by
  have v := ok.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,terms,_,_,_,loss⟩ := v
  unfold valuation
  simp only [restricted,BookSanctions.file,File.assessLoss,File.itemize,Option.any,Option.bind,
    terms,keep,bne_self_eq_false,Bool.false_eq_true,if_false] at loss ⊢
  exact loss

theorem same_price : (BookSanctions.account q).price (restricted q u) {}
    q.interest.cut q.interest.knownThrough = .ok (price q) :=
  ok.2.2.2.2.2.2.2.1

def ceiling := LiabilityCapConsistency.effectiveCeiling (assessment q u).history

def reduced (loss : Loss) (n : Nat) : AmountsDue :=
  let i := q.interest.history.accrual.amount
  allocate ⟨i,n,min (loss.net-i-n) (ceiling q u)⟩ (payments q)

theorem calculate (v : ready q u) (loss : Loss) (read : valuation q u = .ok loss) (n : Nat) :
    jointBalances (hearing q) (restricted q u) n (BookSanctions.account q) {} q.terms.relation =
      .ok (reduced q u loss n) := by
  let l := ledger q ok
  let m : InterestLedger (hearing q) (restricted q u) (BookSanctions.account q) {} q.terms.relation :=
    ⟨⟨l.restored,l.penalties,l.damages,loss,l.complete,l.rests,l.fines,l.payments,read⟩,
      l.rows,price q,min (max 1 loss.net) (ceiling q u),l.same,l.mode,l.inForce,same_price q ok u,
      LiabilityCapConsistency.amount_result _ _ _ _ v,l.receipts⟩
  rw [ledger_exact m n]
  change Except.ok (allocate ⟨q.interest.history.accrual.amount,n,
    min (loss.net-q.interest.history.accrual.amount-n) (min (max 1 loss.net) (ceiling q u))⟩
      (payments q)) = _
  rw [← Nat.min_assoc,Nat.min_eq_left (show loss.net-q.interest.history.accrual.amount-n ≤ max 1 loss.net by omega)]
  rfl

theorem capped_total (loss : Loss) (n : Nat) :
    let fixed := q.interest.history.accrual.amount + n
    (reduced q u loss n).total =
      min (max fixed loss.net) (fixed + ceiling q u) - (payments q).total := by
  intro fixed
  rw [reduced,conservation]
  simp only [AmountsDue.total]
  omega

theorem no_increase (n : Nat) :
    (reduced q u q.interest.history.loss n).total ≤ (settled q n).total := by
  rw [capped_total,BookSanctions.total]
  exact Nat.sub_le_sub_right (Nat.min_le_left ..) _

end Obligations.Audit.BookLoss
