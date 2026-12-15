import Audit.BookQuotaTrace
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem safe (b : Amounts) (s : Step) (x : Amounts) (h : allowed b s x) :
    sum (view x s.groups) + (s.wire.units - sum (view b s.groups)) = s.wire.units ∧
    ∀ i, x i ≤ b i := by
  refine ⟨conserve _ _ _ h.1,?_⟩
  intro i
  by_cases m : i ∈ keys s.groups
  · have a := h.1
    clear h
    generalize s.groups = gs at a m
    generalize s.wire.units = p at a
    induction gs generalizing p with
    | nil => cases m
    | cons g gs ih =>
      rcases (ChoiceLossBook.mem_append ..).mp m with hit|hit
      · have f := a.1.2
        clear ih a m
        generalize total (g.map b) = d at f
        split at f <;> induction g with
        | nil => cases hit
        | cons j g step =>
          cases hit with
          | head => exact f.1
          | tail _ t =>
            first | exact step t f.2.2 | exact step t f.2.2.2
      exact ih hit _ a.2
  rw [h.2 i m]
  exact Nat.zero_le _

def finish : Trace → Amounts → Amounts
  | [],b => b
  | x::xs,b => finish xs (reduceBy b x)

theorem final_exact (ss : List Step) (b out : Amounts) (h : wellFormed ss)
    (e : result ss b = .ok out) (xs : Trace) (a : admissible ss b xs) :
    finish xs b = out := by
  induction ss generalizing b xs with
  | nil => cases xs with
    | nil => exact Except.ok.inj e
    | cons => contradiction
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons i xs =>
      rw [result] at e
      split at e
      · contradiction
      rename_i clear
      have eq : i = allocate s b := ((allocation _ _ _ _ (h s (.head _))).mp
        ⟨forced _ _ _ ((clean ..).mp clear) a.1.1,a.1.2⟩).2
      subst i
      exact ih _ (fun t m => h t (.tail _ m)) e xs a.2

end Obligations.Audit.BookQuota
