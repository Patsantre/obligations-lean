import Audit.RedressSearch

namespace Obligations.Audit.RedressProjection
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressDossier RedressReplay RedressInclusive RedressSearch
open ReturnCapacity (sum)
variable {K P I H R : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (t : Moment) (s : State K P) (cap : Nat) (archive : List (Row K P))
    (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)
    (rate : I → Interest) (basis : I → Basis K P)

def credit (i : I) := sum (RedressPostings.here s (proc i).demand t) archive
def full (i : I) := (basis i).interest + (basis i).sanction + (basis i).above + (basis i).other
def offset (i : I) := min (full basis i) (credit t s archive proc i)

/-- Когда зачтённая сумма больше всех потерь, остаток равен нулю,
а размер ответственности всё равно ограничен размером потерь. -/
theorem projection (a : Consistency.Assessment H R) (x : I → Nat)
    (ok : Possible f t s cap archive ids proc facts rate basis a x)
    (i : I) (m : i ∈ ids)
    (h : RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive) :
    ∃ out, assess f (proc i) (reserve (facts i) (reserved ids basis x i)) (rate i) t = .ok out ∧
      out.grossLiability = offset t s archive proc basis i + x i ∧
      RedressPool.net out = x i ∧ out.satisfied = credit t s archive proc i := by
  obtain ⟨_,⟨past,posted,bound⟩,runs⟩ := ok
  obtain ⟨out,run,_,net,w⟩ := runs i m
  refine ⟨out,run,?_,net,w.credited⟩
  rw [h.route] at run
  obtain ⟨xs,u,v⟩ := RedressAward.booked _ _ _ _ _ _ _ _ _ _ _ _ _ run
  have rows : OwnCopies.Copy (RedressRecords.raw (facts i) s.initial t) xs :=
    RedressRecords.copy (facts i) _ _ xs v.rows
  have bal : u + out.satisfied = sum RedressPool.paid archive := by
    rw [v.allocation,← OwnCopies.same_sum rows h.rows RedressPool.paid]
    apply ReturnCapacity.sum_eq
    intro z _
    simp [RedressPostings.included,RedressPool.paid]
  have val := v.charge
  simp only [RedressAward.room,reserve,posted,Except.toOption,Option.getD,h.terms,applyLimit] at val
  have cr : out.satisfied = credit t s archive proc i := w.credited
  unfold fixed at bound
  unfold offset full
  rw [← cr]
  unfold RedressPool.net at net
  unfold reserved at val
  rw [ReturnCapacity.add ids (fun j => principal (basis j)) x] at val
  have part := RedressPool.atom i ids (fun j => principal (basis j) + x j) m
  rw [ReturnCapacity.add ids (fun j => principal (basis j)) x] at part
  dsimp only [principal] at part
  unfold principal at val bound
  split at val <;> change Except.ok _ = Except.ok _ at val <;> injection val <;> omega

end Obligations.Audit.RedressProjection
