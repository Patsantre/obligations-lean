import Audit.BookReconcileResolve
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem replay_equiv (ss : List Step) (b : Amounts) (x : Step → Amounts) (ok : wellFormed ss) :
    follows x ss b ↔ BookRefine.factor ss b = 1 ∧ admissible ss b (ss.map x) := by
  rw [BookRefine.original _ _ ok]
  constructor
  · intro h
    refine ⟨⟨_,computed _ _ ok _ h⟩,?_⟩
    induction ss generalizing b with
    | nil => trivial
    | cons s ss ih =>
      have v := ok s (.head _)
      obtain ⟨f,e⟩ := (allocation _ _ _ _ v).mp h.1
      have a := realized false b s v
      have eq := ((allocation _ _ _ _ v).mp ⟨forced _ _ _ f a.1,a.2⟩).2
      exact ⟨(e.trans eq.symm).symm ▸ a,ih _ (fun t m => ok t (.tail _ m)) h.2⟩
  rintro ⟨⟨out,e⟩,a⟩
  induction ss generalizing b with
  | nil => trivial
  | cons s ss ih =>
    rw [result] at e
    split at e
    · contradiction
    rename_i clear
    have f : lawful b s.groups s.wire.units (x s) :=
      ⟨forced _ _ _ ((clean ..).mp clear) a.1.1,a.1.2⟩
    have eq : x s = allocate s b := ((allocation _ _ _ _ (ok s (.head _))).mp f).2
    refine ⟨f,ih _ (fun t m => ok t (.tail _ m)) a.2 ?_⟩
    rw [eq]
    exact e

open BookRefund (Case Sources ids backed)
def fileOf (cs : List Case) (ss : List Step) : File := ⟨ids cs,ss,opening cs⟩

theorem valid_archive (cut seen : Moment) (os : Sources) (cs : List Case) (ss : List Step)
    (facts : String → Facts) (a : backed cut seen os cs (BookCascade.wires ss))
    (c : cleared cut cs ss facts) : validFile (fileOf cs ss) := by
  refine ⟨a.1,a.2.1,ready _ _ _ _ c,?_⟩
  intro s m
  have h := (c.2 s m).2
  simp only [ranking,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact h.1.2

end Obligations.Audit.BookReconcile
