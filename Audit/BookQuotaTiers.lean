import Audit.BookQuotaGroup
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def accepts : Tiers → Nat → Tiers → Prop
  | [],_,[] => True
  | g::gs,p,r::rs => quota g p r ∧ accepts gs (p-total g) rs
  | _,_,_ => False

def choose (high : Bool) : Tiers → Nat → Tiers
  | [],_ => []
  | g::gs,p => pick high g p :: choose high gs (p-total g)

theorem feasible (high : Bool) (gs : Tiers) (p : Nat) : accepts gs p (choose high gs p) := by
  induction gs generalizing p with
  | nil => trivial
  | cons g gs ih => exact ⟨possible ..,ih _⟩

theorem conserve (gs : Tiers) (p : Nat) (rs : Tiers) (h : accepts gs p rs) :
    sum rs + (p - sum gs) = p := by
  induction gs generalizing p rs with
  | nil => cases rs <;> simp_all [accepts,sum]
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have a := ih _ _ h.2
      rw [sum,sum,h.1.1]
      omega

theorem coincide (gs : Tiers) (p : Nat) (e : choose false gs p = choose true gs p) :
    integral gs p := by
  induction gs generalizing p with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨a,b⟩ := List.cons.inj e
    refine ⟨?_,ih _ b⟩
    by_cases z : total g = 0
    · simp [fits,z]
    exact endpoints _ _ _ (by omega) a

theorem forced (gs : Tiers) (p : Nat) (rs : Tiers) (ok : integral gs p)
    (h : accepts gs p rs) : funded gs p rs := by
  induction gs generalizing p rs with
  | nil => cases rs <;> exact h
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      refine ⟨?_,ih _ _ ok.2 h.2⟩
      have a := h.1.2
      split at a
      · exact a
      exact unique_rows _ _ _ _ a ok.1

theorem criterion (gs : Tiers) (p : Nat) :
    integral gs p ↔ ∀ x y, accepts gs p x → accepts gs p y → x = y := by
  constructor
  · intro ok x y a b
    exact ((BookImpute.solve ..).mp (forced _ _ _ ok a)).2.trans
      ((BookImpute.solve ..).mp (forced _ _ _ ok b)).2.symm
  intro h
  exact coincide _ _ (h _ _ (feasible ..) (feasible ..))

end Obligations.Audit.BookQuota
