import Audit.BookSecondaryTests
import Obligations.LiabilityLimits
namespace Obligations.Audit.BookCeiling
open Damages
open Surety (Moment)
variable {K P : Type}

theorem capped (l : Limit) (n b x : Nat) (t : Moment)
    (h : l.apply (Key := K) n t = .ok x) :
    l.apply (Key := K) (min n b) t = .ok (min x b) := by
  cases l with
  | full => cases h; rfl
  | byLaw a =>
    simp [Limit.apply,pure,Except.pure] at h ⊢
    omega
  | inAdvance a intent =>
    cases m : intent.atTime t <;>
      simp [Limit.apply,m,pure,Except.pure,bind,Except.bind,throw] at h ⊢ <;>
      repeat' first | contradiction | split at h | split | simp_all | omega

def statutory (f : LimitTerms K P) (n : Nat) :=
  (f.statute.bind (·.ceiling)).elim n (min n)

def legacy : Limit → Option Nat
  | .byLaw b => some b
  | _ => none

theorem uncertain (f : LimitTerms K P) (l : Limit) (c : CapClause K)
    (n x : Nat) (cut known : Moment) (why : Issue K)
    (cl : f.clause = some c) (status : f.clauseStatus cut known (legacy l) = .unresolved why)
    (ok : l.apply (Key := K) (statutory f n) known = .ok x) :
    f.bound l n cut known = .ok x ↔
      l.apply (Key := K) (min (statutory f n) c.cap) known = .ok x := by
  rw [capped l _ _ _ _ ok]
  unfold statutory at ok
  cases l <;> simp [legacy] at status <;>
    simp only [LimitTerms.bound,cl,status,ok,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw,Except.ok.injEq] <;> split <;> simp <;> omega

end Obligations.Audit.BookCeiling
