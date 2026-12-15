import Audit.BookActRegisterComplete
import Audit.BookPartRegisterFuture
namespace Obligations.Audit.BookPartRegister
open PartialPerformance PartialPerformanceConsistency BookTerms
open Consistency Composition
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

open BookPrioritySheet BookFill.ChargeTests BookPriority
set_option maxHeartbeats 4000000

structure Version where
  split : Division
  later : Policy

def fits (b : Basis) (v : Version) :=
  decide (v.split = .divisible) || !appliesPart b

theorem certain (b : Basis) (o z : Outcome)
    (h : Witness partialOffer (question b) o) (k : Witness partialOffer (question b) z) :
    o = z := by
  by_cases a : appliesPart b = true
  · have eq := (payment b o h).1.symm.trans (payment b z k).1
    simpa [a] using eq
  exact ((payment b o h).2 a).trans ((payment b z k).2 a).symm

theorem partExact (b : Basis) (v : Version) (o : Outcome)
    (h : Witness partialOffer (question b) o) :
    Witness partialOffer (restricted v.split (question b)) o ↔ fits b v = true := by
  have validQ : partialOffer.admissible (question b) := by change Surety.Moment.before _ _ = false; rfl
  have size : (question b).history.offer.IsPart := by
    change 0 < 1000 ∧ 1000 < 1500
    decide
  have scope : (question b).history.enrichment.Applies311 ↔ appliesPart b = true :=
    (scope311 _).symm.trans (partScope b)
  have k := joint_part v.split (question b) validQ
  have test : fits b v = true ↔ v.split = .divisible ∨ ¬ appliesPart b = true := by
    simp [fits]
  rw [scope,and_iff_left size] at k
  rw [test,← k]
  constructor
  · exact fun w => ⟨o,h,w⟩
  rintro ⟨z,w,t⟩
  rw [certain b o z h w]
  exact t

def mode (b : Basis) (v : Version) := enabled v.split (appliesPart b)
def result (b : Basis) (v : Version) : Report := trace (mode b v) v.later 500

def report (b : Basis) (v : Version) (posted : Option Nat) (o : Outcome) (r : Report) :=
  Witness partialOffer (restricted v.split (question b)) o ∧
  ∃ n, posted = some n ∧
    cappedOut.file.collectiblePrincipal 7 limited.demand none limited.imputation = .ok (1500 - n) ∧
    ∀ ss, BookPartRegister.valid v.split (appliesPart b) v.later (1500 - n) ss (r ss)

theorem reportExact (b : Basis) (v : Version) (posted : Option Nat) (o : Outcome)
    (cash : posted = some 1000) (h : Witness partialOffer (question b) o) (r : Report) :
    report b v posted o r ↔ fits b v = true ∧ r = result b v := by
  rw [report,partExact b v o h]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨n,e,_,all⟩
    have k := Option.some.inj (e.symm.trans cash)
    subst n
    funext ss
    exact (traceExact ..).mp (all ss)
  rintro rfl
  exact ⟨1000,cash,limited_run.2.2.2.1,fun ss => (traceExact ..).mpr rfl⟩

end Obligations.Audit.BookPartRegister
