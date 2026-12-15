import Audit.BookCascadeShares
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable (b : Amounts) (gs : Groups) (p : Nat) (x : Amounts)

def lawful := funded (view b gs) p (view x gs) ∧ ∀ i, i ∉ keys gs → x i = 0

theorem equal_on (y : Amounts) (e : view x gs = view y gs) :
    ∀ i ∈ keys gs, x i = y i := by
  induction gs with
  | nil => intro i m; cases m
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.cons.inj e
    intro i m
    rcases (ChoiceLossBook.mem_append ..).mp m with a|a
    · clear ih tail e
      change g.map x = g.map y at head
      clear m
      induction g with
      | nil => cases a
      | cons j g step =>
        cases a with
        | head => exact (List.cons.inj head).1
        | tail _ h => exact step h (List.cons.inj head).2
    exact ih tail i a

theorem allocation (ok : distinct (keys gs)) :
    lawful b gs p x ↔ integral (view b gs) p ∧ x = share b gs p := by
  rw [lawful,BookImpute.solve,← credit_view _ _ _ ok]
  constructor
  · rintro ⟨⟨h,e⟩,off⟩
    refine ⟨h,funext fun i => ?_⟩
    by_cases m : i ∈ keys gs
    · exact equal_on _ _ _ e _ m
    rw [off i m,outside _ _ _ _ m]
  rintro ⟨h,rfl⟩
  exact ⟨⟨h,rfl⟩,outside b gs p⟩

theorem limited (h : lawful b gs p x) (i : String) : x i ≤ b i := by
  by_cases m : i ∈ keys gs
  · have a := h.1
    clear h
    induction gs generalizing p with
    | nil => cases m
    | cons g gs ih =>
      rcases (ChoiceLossBook.mem_append ..).mp m with hit|hit
      · have s := a.1
        generalize total (List.map b g) = den at s
        clear ih a m
        induction g with
        | nil => cases hit
        | cons j g step =>
          cases hit with
          | head => exact s.1
          | tail _ t => exact step t s.2.2
      exact ih _ hit a.2
  rw [h.2 i m]
  exact Nat.zero_le _

theorem amount (h : lawful b gs p x) :
    sum (view x gs) + (p - sum (view b gs)) = p := by
  rw [whole _ _ _ h.1]
  omega

end Obligations.Audit.BookCascade
