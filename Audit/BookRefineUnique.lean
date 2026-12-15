import Audit.BookRefineHistory
namespace Obligations.Audit.BookRefine
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem lift_run (k : Nat) (ss : List Step) (b out : Amounts)
    (h : wellFormed ss) (ok : result ss b = .ok out) :
    runAt k ss b = .ok (times k out) := by
  induction ss generalizing b with
  | nil => cases ok; rfl
  | cons s ss ih =>
    rw [result] at ok
    split at ok
    · contradiction
    rename_i e
    exact (advance _ _ (h s (.head _)) e k (enlarge k ss)).trans
      (ih _ (fun t m => h t (.tail _ m)) ok)

theorem independent (k l : Nat) (ss : List Step) (b x y : Amounts)
    (h : wellFormed ss) (a : runAt k ss b = .ok x) (d : runAt l ss b = .ok y) :
    times l x = times k y := by
  have f := lift_run l _ _ _ (valid k _ h) a
  have g := lift_run k _ _ _ (valid l _ h) d
  simp only [runAt,twice,compose,Nat.mul_comm l k] at f g
  exact Except.ok.inj (f.symm.trans g)

end Obligations.Audit.BookRefine
