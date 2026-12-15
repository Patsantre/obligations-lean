import Audit.BookBandsLifecycle
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety Lifecycle
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (u : Band) (w : Window) (day : Nat) (xs : List (Submission Id Party)) (cut : Option Moment)
  (a : Nat → Bool)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem gather_active (h : ∀ f ∈ xs, a f.filedOn = t.activeOn f.filedOn) (r : Pair) :
    gather {t with activeOn := a} key tr part w day cut xs r =
      gather t key tr part w day cut xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons f xs ih =>
    have e : step {t with activeOn := a} key tr part w day cut f r =
        step t key tr part w day cut f r := by simp only [step,admitted,h f (by simp)]
    obtain ⟨z,eq,_⟩ := one_step t key tr part w day cut true true 0 f r
    unfold gather
    rw [List.forIn_cons,List.forIn_cons,e,eq]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) z

theorem protected_active (h : ∀ f ∈ xs, a f.filedOn = t.activeOn f.filedOn) :
    protection {t with activeOn := a} key tr part u w day xs cut =
      protection t key tr part u w day xs cut := by
  rw [protection_impl,protection_impl,gather_active _ _ _ _ _ _ _ _ _ h]

open Lean in
elab "availableImpl%" : term => do
  let n := Name.num `_private.Obligations.Surety 0 ++ `Obligations.Surety.Terms.availableTotal
  return mkConst n

theorem amount_active (h : a day = t.activeOn day)
    (ds : List (Debt Id Party)) (j : List (Receipt Id)) (loss : Option (Id × Impairment))
    (hearing : Option (Hearing Id Party)) :
    ({t with activeOn := a} : Terms Id Party).amount day ds j loss hearing =
      t.amount day ds j loss hearing := by
  have e (p : Option (Pleas Id Party)) (l : Option Nat) :
      availableImpl% {t with activeOn := a} day ds j loss p l =
        availableImpl% t day ds j loss p l := by
    conv => lhs; whnf
    conv => rhs; whnf
    simp only [h]
    rfl
  simp only [Terms.amount,e]
  rfl

end Obligations.Audit.BookBands
