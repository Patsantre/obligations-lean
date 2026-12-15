import Audit.BookCascadeHistory
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (ss : List Step) (b : Amounts)

theorem substitute (x y : Step → Amounts) (eq : ∀ s ∈ ss, x s = y s) (h : follows x ss b) :
    follows y ss b := by
  induction ss generalizing b with
  | nil => trivial
  | cons s ss ih =>
    rw [follows,← eq _ (.head _)]
    exact ⟨h.1,ih _ (fun j m => eq j (.tail _ m)) h.2⟩

theorem attainable (valid : wellFormed ss) (sep : distinct (numbers (wires ss))) (u : Amounts) :
    result ss b = .ok u ↔ ∃ x, follows x ss b ∧ endAt x ss b = u := by
  constructor
  · intro run
    suffices ex : ∃ x, follows x ss b by
      obtain ⟨x,h⟩ := ex
      exact ⟨x,h,Except.ok.inj ((computed _ _ valid x h).symm.trans run)⟩
    induction ss generalizing b with
    | nil => exact ⟨fun _ => b,trivial⟩
    | cons s ss ih =>
      rw [result] at run
      split at run
      · contradiction
      rename_i clear
      obtain ⟨y,h⟩ := ih _ (fun j m => valid j (.tail _ m)) sep.2 run
      let x := fun j : Step => if j.wire.id = s.wire.id then allocate s b else y j
      have same : x s = allocate s b := if_pos rfl
      refine ⟨x,?_⟩
      rw [follows,same]
      refine ⟨(allocation _ _ _ _ (valid s (.head _))).mpr ⟨(clean ..).mp clear,rfl⟩,
        substitute _ _ y x ?_ h⟩
      intro j m
      have ne : j.wire.id ≠ s.wire.id := fun e =>
        sep.1 (List.mem_map.mpr ⟨j.wire,List.mem_map.mpr ⟨j,m,rfl⟩,e⟩)
      exact (if_neg ne).symm
  rintro ⟨x,h,rfl⟩
  exact computed _ _ valid x h

theorem account (x : Step → Amounts) (h : follows x ss b) (i : String) :
    endAt x ss b i + BookImpute.total (ss.map (fun s => x s i)) = b i := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    have le := limited _ _ _ _ h.1 i
    have eq := ih _ h.2
    rw [endAt,List.map,BookImpute.total]
    unfold reduceBy at *
    omega

end Obligations.Audit.BookCascade
