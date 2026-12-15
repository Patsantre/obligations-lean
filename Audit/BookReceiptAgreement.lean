import Audit.BookReceiptAccounts
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

open DesignatedPayment

structure Context (t : Tender s) where
  opening : Accounts s
  request : Option Nat
  ready : Bool

variable (ctx : Context t) (r : Route) (day : Nat)

def view : Assessment (History t) Unit :=
  ⟨⟨⟨ctx.opening,snapshot r day t⟩,ctx.request,ctx.ready⟩,⟨day,0⟩,⟨day,0⟩,()⟩

variable [DecidableEq K] [DecidableEq P]
def result :=
  accounts t ctx.opening (credit r day t)
    (decide (day < r.cash.day) && t.proof.waitExcused day ctx.request ctx.ready)

theorem read_day (o : Outcome) :
    Witness recipient (view ctx r day) o ↔ o = result ctx r day := by
  have valid : recipient.admissible (view ctx r day) := by
    change Surety.Moment.before ⟨day,0⟩ ⟨day,0⟩ = false
    simp [Surety.Moment.before]
  rw [solution _ valid]
  simp only [exactOutcome,view,snapshot_exact]
  rfl

theorem same_day (n : Nat) :
    (∃ o, Witness recipient (view ctx r day) o ∧
      Witness recipient (view ctx (broad r) day) o ∧ o.credited = n) ↔
      report r day t = some n := by
  simp only [read_day,report]
  constructor
  · rintro ⟨o,rfl,b,h⟩
    have eq := congrArg Outcome.credited b
    change credit r day t = credit (broad r) day t at eq
    rw [if_pos eq.symm,show credit r day t = n from h]
  split
  · rename_i h
    intro eq
    refine ⟨result ctx r day,rfl,?_,Option.some.inj eq⟩
    unfold result
    rw [h]
    rfl
  · exact False.elim

theorem all_days :
    (∃ os : Nat → Outcome, ∀ k, Witness recipient (view ctx r k) (os k) ∧
      Witness recipient (view ctx (broad r) k) (os k)) ↔
      report r r.cash.day t ≠ none := by
  constructor
  · rintro ⟨os,h⟩
    have pair := h r.cash.day
    rw [(same_day ctx r r.cash.day (os r.cash.day).credited).mp ⟨_,pair.1,pair.2,rfl⟩]
    simp
  intro ok
  refine ⟨fun k => result ctx r k,fun k => ?_⟩
  have same : report r k t ≠ none := by
    intro gap
    obtain ⟨stranger,a,le,lt⟩ := (gap_iff ..).mp gap
    exact ok ((gap_iff ..).mpr ⟨stranger,a,Nat.le_refl _,Nat.lt_of_le_of_lt
      (seen_bounds _ le).1 lt⟩)
  cases eq : report r k t with
  | none => exact (same eq).elim
  | some n =>
    obtain ⟨o,h,g,_⟩ := (same_day ctx r k n).mpr eq
    have ho := (read_day ctx r k o).mp h
    subst o
    exact ⟨h,g⟩

end Obligations.Audit.BookReceipt
