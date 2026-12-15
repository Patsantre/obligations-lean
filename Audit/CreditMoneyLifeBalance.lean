import Audit.CreditMoneyLifeFixed

namespace Obligations.Audit.CreditMoneyLifeBalance
open CreditMoneyCatalog CreditMoneyLife CreditMoneyLifeStep CreditMoneyLifeSeries
open CreditMoneyVersions CreditMoneyReplay
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P] {k : Key P}

def outstanding : State k → Nat
  | .live _ r => (r ()).due
  | _ => 0

def rise : State k → State k → Nat
  | .waiting,.live v _ => before v.frame ()
  | .live u _,.live v _ => (change u v ()).rise
  | _,_ => 0

def fall : State k → State k → Nat
  | .live u _,.live v _ => (change u v ()).fall
  | _,_ => 0

def used : State k → Nat
  | .live _ r => (r ()).credited
  | _ => 0

def unused : State k → Nat
  | .live _ r => (r ()).unused
  | _ => 0

def cash : State k → Nat
  | .live v _ => (step v.frame).cash ()
  | _ => 0

theorem stepBalance (s : Reading) (t : Moment) (x : Slice P) (p q : State k)
    (ok : valid s (some t) p x q) :
    outstanding p + rise p q = outstanding q + used q + fall p q ∧
    cash q = used q + unused q := by
  rcases ok with ⟨_,quietly⟩|⟨e,_,n,r,base,⟨ready,h⟩,rfl⟩
  · cases p <;> cases q <;>
      simp [quiet,closed,rise,fall,outstanding,cash,used,unused] at quietly ⊢
    exact quietly.2
  let v := single x k e
  have bal := CreditMoneyConservation.single s (fun _ => n) (step v.frame) r ready h ()
  change (r ()).credited + (r ()).due = n ∧
    (r ()).credited + (r ()).unused = (step (single x k e).frame).cash () at bal
  refine ⟨?_,bal.2.symm⟩
  cases p <;> simp only [basis,rise,fall,outstanding,used] at base ⊢ <;>
    first | contradiction | omega

def changes (f : State k → State k → Nat) : State k → List (State k) → Nat
  | _,[] => 0
  | p,q::qs => f p q + changes f q qs

def finalDue : State k → List (State k) → Nat
  | p,[] => outstanding p
  | _,q::qs => finalDue q qs

open CreditMoneySeries (sum)

theorem series (s : Reading) (t : Moment) (xs : List (Slice P)) (p : State k)
    (qs : List (State k)) (ok : path s (some t) p xs qs) :
    outstanding p + changes rise p qs = finalDue p qs + sum used qs + changes fall p qs ∧
    sum cash qs = sum used qs + sum unused qs := by
  induction xs generalizing t p qs with
  | nil =>
    cases qs
    · simp [sum,changes,finalDue]
    contradiction
  | cons x xs ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [path] at ok
      have b := stepBalance s t x p q ok.1
      have tail := ih x.time q qs ok.2
      simp only [changes,finalDue,sum]
      omega

end Obligations.Audit.CreditMoneyLifeBalance
