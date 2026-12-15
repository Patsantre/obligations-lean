import Audit.BookCoincideUnion
import Audit.BookCoincideStatement
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

open Confusion
variable [DecidableEq P]

def translate (s : Share P) : Obligation P Nat := ⟨s.debtor,s.creditor,.perform s.remaining⟩

theorem translation (out : UnionResult P) :
    faithful (out.shares.map translate) ↔ clean out := by
  rw [faith_iff]
  constructor
  · exact fun h x m => h _ (List.mem_map.mpr ⟨x,m,rfl⟩)
  intro h x m
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
  exact h y u

def disclosed (out : UnionResult P) := out.shares.filter fun x => decide (x.debtor ≠ x.creditor)

theorem presented (out : UnionResult P) :
    faithful ((disclosed out).map translate) ∧
    ∀ s, s ∈ disclosed out ↔ s ∈ out.shares ∧ s.debtor ≠ s.creditor := by
  have ex (x) : x ∈ disclosed out ↔ x ∈ out.shares ∧ x.debtor ≠ x.creditor := by
    simp only [disclosed,List.mem_filter,decide_eq_true_eq]
  refine ⟨(faith_iff _).mpr ?_,ex⟩
  intro x h
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
  exact ((ex s).mp m).2

theorem ordinary (u : Confusion.Union P) (price : Principal P) (seen : Moment)
    (earlier : List PriorEvent) (out : UnionResult P)
    (orig : price.price.target.creditor ≠ price.price.target.debtor)
    (outside : ∀ state, price.chain.atTime u.registration.effective = .ok state →
      state.account.holder ≠ price.price.target.debtor)
    (h : u.atRegistration price seen .ordinary earlier = .ok out) :
    faithful (out.shares.map translate) ∧ disclosed out = out.shares := by
  have ok := registration _ _ _ _ _ orig outside h
  refine ⟨(translation out).mpr ok,?_⟩
  unfold disclosed
  have keep (xs : List (Share P)) (diff : ∀ x ∈ xs, x.debtor ≠ x.creditor) :
      xs.filter (fun x => decide (x.debtor ≠ x.creditor)) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => have hh := ih (fun y m => diff _ (.tail _ m)); simp [diff x (.head _)] at hh ⊢; exact hh
  exact keep _ ok

def principal (amount : Nat) : Principal String :=
  { contract := "заказ", dueDay := 4, chain := {base := {
      claim := ⟨"цена","Д","К",.money "рубль",100,true,.ordinary⟩,opening := tm 1,completeThrough := tm 40,
      proposal := {id := "уступка",move := ⟨"цена","Д","К","Ф",tm 5⟩,route := .agreement true true},
      scope := {principal := .amount amount}}}}

def combine (members : List String) (registered : Bool) (amount : Nat) (rule : IdentityRule) :=
  let u : Confusion.Union String :=
    ⟨"запись",.merger,members,"П",⟨tm 10,.decided registered (tm 14)⟩⟩
  u.atRegistration (principal amount) (tm 15) rule

theorem examples :
    (combine ["Д","К"] true 40 .ordinary).map (fun o => (o.shares,o.extinguished)) =
      .ok ([⟨"П","Ф",40⟩],60) ∧
    (combine ["Д","К"] true 40 (.byNature "условие")).map (fun o => (o.shares,disclosed o,o.extinguished)) =
      .ok ([⟨"П","Ф",40⟩,⟨"П","П",60⟩],[⟨"П","Ф",40⟩],0) ∧
    (combine ["Д","К"] true 40 .unresolved).map UnionResult.shares = .error (.title .merger) :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookCoincide
