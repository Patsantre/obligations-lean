import Audit.BookRefineUnique
namespace Obligations.Audit.BookRefine
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem prefix_ok (ss ts : List Step) (b out : Amounts)
    (ok : result (ss ++ ts) b = .ok out) :
    ∃ u, result ss b = .ok u ∧ result ts u = .ok out := by
  induction ss generalizing b with
  | nil => exact ⟨b,rfl,ok⟩
  | cons s ss ih =>
    rw [List.cons_append,result] at ok
    split at ok
    · contradiction
    rename_i e
    obtain ⟨u,a,d⟩ := ih _ ok
    exact ⟨u,by rw [result,e]; exact a,d⟩

theorem all_prefixes (k l : Nat) (ss ts : List Step) (b x y : Amounts)
    (h : wellFormed (ss ++ ts)) (a : runAt k (ss ++ ts) b = .ok x)
    (d : runAt l (ss ++ ts) b = .ok y) :
    ∃ u v, runAt k ss b = .ok u ∧ runAt l ss b = .ok v ∧ times l u = times k v := by
  simp only [runAt,enlarge,List.map_append] at a d
  obtain ⟨u,f,_⟩ := prefix_ok _ _ _ _ a
  obtain ⟨v,g,_⟩ := prefix_ok _ _ _ _ d
  exact ⟨u,v,f,g,independent _ _ _ _ _ _
    (fun s m => h s ((ChoiceLossBook.mem_append ..).mpr (.inl m))) f g⟩

theorem unchanged (ss : List Step) (b out : Amounts) (ok : result ss b = .ok out) :
    factor ss b = 1 := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    rw [result] at ok
    split at ok
    · contradiction
    rename_i e
    have z : unitFor s b = 1 := by simp [unitFor,e]
    have a : times 1 b = b := by funext i; simp [times]
    have w : ∀ t, magnify 1 t = t := by intro t; simp [magnify]
    have r : enlarge 1 ss = ss := by simp [enlarge,funext w]
    simp only [factor,List.length_cons,refineFor,z,r,a,w,Nat.mul_one]
    exact ih _ ok

theorem original (ss : List Step) (b : Amounts) (h : wellFormed ss) :
    factor ss b = 1 ↔ ∃ out, result ss b = .ok out := by
  constructor
  · intro e
    have w : ∀ t, magnify 1 t = t := by intro t; simp [magnify]
    have a : times 1 b = b := by funext i; simp [times]
    simpa [e,runAt,enlarge,funext w,a] using (finite ss b h).2
  rintro ⟨out,ok⟩
  exact unchanged _ _ _ ok

end Obligations.Audit.BookRefine
