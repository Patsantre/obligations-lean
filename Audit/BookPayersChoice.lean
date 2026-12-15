import Audit.BookPayersGreedy
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (i : K) (zs : List (Slice K)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)

theorem free_sub (r : Row K) (m : r ∈ free cs) : r ∈ cs := by
  induction cs with
  | nil => cases m
  | cons a cs ih =>
    rw [free] at m
    split at m
    · exact .tail _ (ih m)
    rcases (mem_put ..).mp m with rfl|h
    · exact .head _
    exact .tail _ (ih h)

def chosen := assign (fun a => (state (merge xs ys) a).reimbursed) (free cs) 0

theorem recast (ok : admitted ls cs i zs) (legal : completes ls cs i zs)
    (e : matchLog zs xs ys = true) :
    admitted ls cs i (chosen cs xs ys) ∧ completes ls cs i (chosen cs xs ys) ∧
    matchLog (chosen cs xs ys) xs ys = true := by
  obtain ⟨rows,fit,valid,each⟩ := necessary ls cs i ok.1 zs legal
  let target := fun a => (state (merge xs ys) a).reimbursed
  have input : funded zs := ⟨fit,ok.2.2.2.2⟩
  have output := built target (free cs) 0
  have agree (r : Slice K) (m : r ∈ zs) : 0 + seen zs r.1.atTime = target r.1.atTime := by
    rw [Nat.zero_add]
    apply (match_iff zs xs ys).mp e
    apply ok.2.2.2.1
    apply free_sub
    rw [←rows]
    exact List.mem_map_of_mem _ m
  have same (a : Moment) : seen (chosen cs xs ys) a = seen zs a := by
    have h := buildAt a target zs (by rw [rows]; exact ordered _) input 0 0
      (Nat.le_refl _) agree (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
    rw [rows,Nat.zero_add,Nat.zero_add] at h
    exact h
  refine ⟨⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,output.2.2⟩,
    sufficient ls cs i ok.1 _ ⟨output.1,output.2.1,valid,?_⟩,?_⟩
  · intro a;rw [same];exact each a
  rw [match_iff] at e ⊢
  intro a h;rw [same,e _ h]

end Obligations.Audit.BookPayers
