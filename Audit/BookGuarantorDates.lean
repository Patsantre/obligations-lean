import Audit.BookGuarantorForm
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

inductive Window where
  | existing | future | both
  deriving DecidableEq

structure Entry (K P : Type) where
  id : K
  debtor : P
  creditor : P
  arose : Nat
  due : Nat
  balance : Nat

def Window.admits (w : Window) (signature arose : Nat) : Bool :=
  match w with
  | .existing => decide (arose ≤ signature)
  | .future => decide (signature < arose)
  | .both => true

def atDate (t : Terms K P) (w : Window) (signature day : Nat) (d : Entry K P) : Nat :=
  if t.selects d.id d.debtor d.creditor && t.activeOn day && t.effectiveFrom ≤ day &&
      signature ≤ day && d.arose ≤ day && d.due ≤ day &&
      w.admits signature d.arose then d.balance else 0

theorem partition (t : Terms K P) (signature day : Nat) (d : Entry K P) :
    atDate t .both signature day d =
      atDate t .existing signature day d + atDate t .future signature day d ∧
    (atDate t .existing signature day d = 0 ∨ atDate t .future signature day d = 0) := by
  by_cases h : d.arose ≤ signature
  · simp [atDate,Window.admits,h,Nat.not_lt_of_ge h]
  · simp [atDate,Window.admits,h,Nat.lt_of_not_ge h]

theorem future_only (t : Terms K P) (signature day : Nat) (d : Entry K P) :
    0 < atDate t .future signature day d ↔
      (d.debtor = t.debtor ∧ d.creditor = t.creditor ∧
       (t.scope = .specified d.id ∨ t.scope = .allExistingAndFuture)) ∧
      t.activeOn day = true ∧ t.effectiveFrom ≤ day ∧ d.arose ≤ day ∧ d.due ≤ day ∧
      signature < d.arose ∧ 0 < d.balance := by
  simp [atDate,Window.admits,selection]
  split
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨sel,e⟩,f⟩,_⟩,g⟩,i⟩,j⟩ := h
    exact ⟨fun z => ⟨(selection ..).mp sel,e,f,g,i,j,z⟩, fun z => z.2.2.2.2.2.2⟩
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · intro z; omega
    rintro ⟨sel,e,f,g,i,j,_⟩
    exact False.elim (h ⟨⟨⟨⟨⟨⟨(selection ..).mpr sel,e⟩,f⟩,by omega⟩,g⟩,i⟩,j⟩)

theorem lost_date (t : Terms K P) (d : Entry K P) (signature day : Nat)
    (h : 0 < atDate t .future signature day d) :
    let prior := {d with arose := signature}
    atDate t .future signature day prior = 0 ∧
    t.selects prior.id prior.debtor prior.creditor = true := by
  have key := (selection ..).mpr ((future_only ..).mp h).1
  simp [atDate,Window.admits,key]

end Obligations.Audit.BookGuarantor
