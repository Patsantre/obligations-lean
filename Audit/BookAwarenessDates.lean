import Audit.BookRemitTests
import Obligations.AssignmentPriority
namespace Obligations.Audit.BookAwareness
open ClaimTransfer
variable {K P : Type}
open Priority
open Surety (Moment)

structure Observation where
  payment : Moment
  review : Moment

def visible (x y : Observation) :=
  !y.payment.before x.payment && !y.review.before x.review

def explains (yes no facts : List Observation) :=
  (∀ y ∈ yes, ∃ x ∈ facts, visible x y = true) ∧
  (∀ z ∈ no, ∀ x ∈ facts, visible x z = false)

def check (yes no : List Observation) := yes.all fun y => no.all fun z => !visible y z

theorem trans (x y z : Observation) (h : visible x y = true) (g : visible y z = true) :
    visible x z = true := by
  simp [visible,Moment.before] at *
  constructor <;> omega

theorem exact (yes no : List Observation) :
    check yes no = true ↔ ∃ facts, explains yes no facts := by
  simp only [check,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨yes,fun y m => ⟨y,m,by simp [visible,Moment.before]⟩,
      fun z n y m => h y m z n⟩
  rintro ⟨facts,p,q⟩ y m z n
  obtain ⟨x,a,b⟩ := p y m
  rw [← Bool.not_eq_true]
  intro v
  have := trans x y z b v
  rw [q z n x a] at this
  contradiction

end Obligations.Audit.BookAwareness
