import Audit.BookBandsScan
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band)
open BookChronology
variable (out : PostedPayments Id Party) (amount : Nat)
  (brief : Submission Id Party → Lawsuits Id Party)
local notation "detail" => fun zs => protection t key tr part u w day zs (some m)
local notation "short" => summaryOf out m day

def within (amount : Nat) (state : State) (p : Protected) :=
  lo amount state ≤ min amount p.confirmed ∧ min amount (upper p) ≤ hi amount state

theorem combine (cap : Nat) (a b : State) (p q r : Protected)
    (h : within cap a p) (g : within cap b q)
    (l : p.confirmed ≤ r.confirmed) (k : q.confirmed ≤ r.confirmed)
    (v : upper r ≤ upper p + upper q) : within cap (merge a b) r := by
  simp only [within,lo,hi,merge] at h g ⊢
  omega

theorem all_lists (active : m.day ≤ day) (simple : ∀ f ∈ xs, direct f)
    (localOK : ∀ f ∈ xs, within amount (short (brief f)) ((detail) [f])) :
    within amount (short (xs.bind brief)) ((detail) xs) := by
  induction xs with
  | nil =>
    have h := no_actions t key tr part w day m u active
    change within amount ⟨0,0,0⟩ ((detail) [])
    simp [within,lo,hi,h]
  | cons f xs ih =>
    change within amount (short (brief f ++ xs.bind brief)) _
    rw [summary_join]
    exact combine _ _ _ _ _ _ (localOK f (by simp))
      (ih (fun a h => simple a (List.mem_cons_of_mem _ h))
        (fun a h => localOK a (List.mem_cons_of_mem _ h)))
      (inclusion t key tr part w day (some m) [f] u (f::xs) (by simp)).1
      (inclusion t key tr part w day (some m) xs u (f::xs)
        (fun _ h => List.mem_cons_of_mem _ h)).1
      (spread t key tr part w day m xs u f active simple)

end Obligations.Audit.BookBands
