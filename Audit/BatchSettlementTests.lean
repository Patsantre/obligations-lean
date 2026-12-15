import Audit.BatchSettlement
import Audit.BatchFieldTests

namespace Obligations.Audit.BatchSettlementTests
open Consistency Composition Discharge PaymentAllocation BatchPayments BatchSettlement
open BatchLiabilityTests
open BatchFieldTests (archive one)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def extra := duty "подряд" price
def start := {book with duties := extra :: book.duties}
def input : Assessment (BatchParagraphs.Input String) Unit := ⟨(start,notices),seen,seen,()⟩
def pay (d : Direction Side) (n : Nat) : Payment String :=
  ⟨query.key,extra.target,by decide,rfl,rfl,
    ⟨.dated 1 1,.unsecured,.unsecured,fun _ => false,d⟩,n⟩
def payments := [pay (.atPayment .first) 600,pay .absent 400,pay (.atPayment .second) 700]

def line (a b x y u : Nat) : Answer := (⟨a,b⟩,fun
  | .debt .first => x
  | .debt .second => y
  | .unapplied => u)
def results := [line 500 0 0 1000 100,line 0 400 0 600 0,line 0 600 0 0 100]

private def extract {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def afterOffset := extract (Setoff.evaluate start notices seen) rfl
noncomputable def initial := opening seen seen afterOffset

theorem source : Setoff.evaluate start notices seen = .ok afterOffset := rfl
theorem balance : afterOffset.book.remaining query.key seen seen = .ok 500 := rfl
theorem second_balance : afterOffset.book.remaining extra.target seen seen = .ok 1000 := rfl
theorem sameHistory : afterOffset.book.history query.key seen seen = .ok history := rfl

theorem valid : (BatchFields.model (BatchIdentityFields.queries archive one) seen).admissible input := by
  obtain ⟨raw,plan,steps⟩ := (Setoff.evaluate_iff_steps ..).mp source
  apply (BatchParagraphs.admissible (BatchIdentityFields.queries archive one) seen input).mpr
  exact ⟨rfl,raw,afterOffset,plan,steps,fun _ =>
    ⟨⟨500,balance⟩,details,⟨rfl,history,sameHistory,rfl⟩,admissible⟩⟩

theorem posted_all : run seen initial payments = some results := by rfl

theorem joint : (model archive one seen payments).admissible input ∧
    ∃ x, Witness (model archive one seen payments) input (x,results) ∧
      finish (opening seen seen x.1.ledger) payments results query.key = some 0 ∧
      finish (opening seen seen x.1.ledger) payments results extra.target = some 0 ∧
      sum (fun r => r.2 .unapplied) results = 200 := by
  have good : (model archive one seen payments).admissible input :=
    ⟨valid,rfl,afterOffset,source,by change (run seen initial payments).isSome = true; rw [posted_all]; rfl⟩
  obtain ⟨x,w⟩ := BatchIdentityFields.realizable archive one seen input valid
  have e : x.1.ledger = afterOffset := Except.ok.inj (w.1.1.1.1.symm.trans source)
  refine ⟨good,x,(computed archive one seen payments input x results rfl).mpr ⟨w,?_⟩,rfl,rfl,rfl⟩
  rw [e]
  exact posted_all

theorem fractional : ¬ ∃ x, Witness (model archive one seen [pay .absent 1]) input x := by
  rintro ⟨⟨x,rs⟩,w⟩
  obtain ⟨base,h⟩ := (computed archive one seen _ input x rs rfl).mp w
  have e : x.1.ledger = afterOffset := Except.ok.inj (base.1.1.1.1.symm.trans source)
  rw [e] at h
  have fail : run seen initial [pay .absent 1] = none := rfl
  exact Option.noConfusion (fail.symm.trans h)

end Obligations.Audit.BatchSettlementTests
