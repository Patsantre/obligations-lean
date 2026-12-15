import Audit.BookUndueGround
namespace Obligations.Audit.BookUndue
open Formation BookCoincide
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Refund where
  fromParty : String
  toParty : String
  units : Nat
  deriving DecidableEq
abbrev Row := ClaimTransfer.Entry String Refund

def total (rs : List Row) := rs.foldr (fun r n => r.event.units + n) 0

variable (t : Transfer) (p : Proof) (cut seen : Moment) (rows : List Row)

def proper (r : Row) :=
  r.event.fromParty = t.recipient ∧ r.event.toParty = t.payer ∧
  r.id ≠ t.id ∧ t.time.before r.time = true ∧ 0 < r.event.units

instance (r : Row) : Decidable (proper t r) := by unfold proper; infer_instance

def through := ClaimTransfer.rowsThrough t.id t.time cut rows true

inductive Failure where
  | assessment (status : Status)
  | journal (why : ClaimTransfer.Issue)
  | wrongRow | excessive
  deriving DecidableEq

def balance : Except Failure Nat := do
  let result := review t p cut seen
  if result ≠ .established then throw (.assessment result)
  let rs ← (through t cut rows).mapError Failure.journal
  if !(rs.all (fun r => decide (proper t r))) then throw .wrongRow
  if total rs > p.portion then throw .excessive
  return p.portion - total rs

def settles (n : Nat) := admitted t p cut seen ∧
  ∃ rs, through t cut rows = .ok rs ∧ (∀ r ∈ rs, proper t r) ∧ total rs + n = p.portion

theorem balance_exact (n : Nat) : balance t p cut seen rows = .ok n ↔ settles t p cut seen rows n := by
  unfold settles
  rw [← review_exact]
  cases e : through t cut rows <;>
    simp [balance,e,Except.mapError,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  · split <;> simp
  split
  · rename_i h
    simp only [h,true_and]
    rename_i rs
    by_cases good : ∀ r ∈ rs, proper t r
    · have yes := List.all_eq_true.mpr (fun r m => decide_eq_true (good r m))
      simp only [yes,Bool.true_eq_false,if_false,and_iff_right good]
      split <;> simp <;> omega
    have bad : (rs.all fun r => decide (proper t r)) = false := by
      simp only [← Bool.not_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact good
    simp [bad,good]
  · rename_i h; simp [h]

def claims (n : Nat) := demand t.recipient t.payer n

theorem reversed (n : Nat) (ok : balance t p cut seen rows = .ok n)
    (q : BookParties.Query String Nat) :
    exactRights (claims t n) q ↔
    0 < n ∧ q.claimant = t.payer ∧ q.respondent = t.recipient ∧ q.content = .perform n := by
  rw [claims,demand_exact,and_iff_right ((balance_exact ..).mp ok).1.1]

theorem conserved (n : Nat) (ok : balance t p cut seen rows = .ok n) :
    ∃ rs, through t cut rows = .ok rs ∧
      min t.sent t.due + total rs + n + (surplus t - p.portion) = t.sent ∧
      t.due < t.sent ∧ n ≤ surplus t := by
  obtain ⟨⟨_,pos,cap,_⟩,rs,read,_,paid⟩ := (balance_exact ..).mp ok
  unfold surplus at *
  exact ⟨rs,read,by omega,by omega,by omega⟩

end Obligations.Audit.BookUndue
