import Audit.BookAwarenessDates
namespace Obligations.Audit.BookAwareness
open ClaimTransfer
variable {K P : Type}
open Priority
open Surety (Moment)

def race : Priority.Order Nat Nat := ⟨some ⟨1,2,⟨0,0⟩,100⟩,[⟨3,4,⟨0,1⟩,100⟩]⟩
def fact (x : Observation) : Knowledge Nat Nat := ⟨5,1,4,.knew,x.payment,x.review⟩
def valid (xs : List Observation) := ∀ x ∈ xs, x.review.before x.payment = false

def risk (xs : List Observation) (y : Observation) :=
  race.paymentRisk 5 6 (⟨7,4,8,100,false⟩ : Payment Nat Nat)
    y.payment (xs.map fact) y.payment y.review

theorem eqBool (a b : Bool) : a = b ↔ (a = true ↔ b = true) := by cases a <;> cases b <;> decide

theorem computed (xs : List Observation) (y : Observation) (h : valid xs) :
    risk xs y = .ok (some ⟨⟨1,2,⟨0,0⟩,100⟩,4,100,false,xs.any (fun x => visible x y)⟩) := by
  simp [risk,race,Priority.Order.paymentRisk,bind,Except.bind,pure,Except.pure,
    show y.payment.before y.payment = false by simp [Moment.before]]
  split
  · rename_i bad
    obtain ⟨e,m,u⟩ := bad
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    have z := h x k
    simp [fact,z,show x.payment.before ⟨0,0⟩ = false by simp [Moment.before]] at u
  simp only [Except.ok.injEq,Option.some.injEq,Risk.mk.injEq]
  simp only [true_and]
  constructor <;> rw [eqBool] <;> simp [List.mem_filter,List.mem_map,fact,visible]
  constructor
  · rintro ⟨_,⟨⟨a,m,rfl⟩,⟨_,u⟩,_⟩,_,v⟩
    exact ⟨a,m,v,u⟩
  rintro ⟨x,m,u,v⟩
  exact ⟨fact x,⟨⟨x,m,rfl⟩,⟨⟨rfl,rfl⟩,v⟩,.inr rfl⟩,rfl,u⟩

end Obligations.Audit.BookAwareness
