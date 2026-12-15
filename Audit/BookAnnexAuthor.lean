import Audit.BookAnnexHistory
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open BookAuthorArchive BookCoercion BookFill.ChargeTests
open BookUnified (answer validHistory)

theorem author105 (xs : List Point) (valid : validHistory xs) (g : Ground)
    (x y : Nat) (a b : Cause) (i j : Nat) (left : cost g x a = some i) (right : cost g y b = some j)
    (date : Bool) (q : Journal → Nat → Prop)
    (requests : demands (record date) endDate (atDay date) (cap date) q) :
    together .author date (answer xs) 0 q xs g x y a b
      ((answer xs).toNat + i) (burden (answer xs) + j) := by
  apply (exact105 ..).mpr
  have ok := BookUnified.construct .author true true true true .deathFirst xs valid
  exact ⟨(BookUnified.decision ..).mpr ok,rfl,requests,i,j,left,right,rfl,rfl⟩

theorem exists_iff (mode : Reading) (xs : List Point) (g : Ground)
    (x y : Nat) (a b : Cause) (date : Bool) (q : Journal → Nat → Prop) (court : Nat) :
    (∃ d u v, together mode date d court q xs g x y a b u v) ↔
    validHistory xs ∧ court = fee mode ∧
      demands (record date) endDate (atDay date) (cap date) q ∧
      (∃ i, cost g x a = some i) ∧ (∃ j, cost g y b = some j) := by
  constructor
  · rintro ⟨d,u,v,h⟩
    obtain ⟨acc,f,req,i,j,l,r,_,_⟩ := (exact105 ..).mp h
    have joint := (BookUnified.decision mode true true true true .deathFirst xs d).mp acc
    exact ⟨(BookUnified.complete mode true true true true .deathFirst xs).mp ⟨d,joint⟩,f,req,⟨i,l⟩,⟨j,r⟩⟩
  rintro ⟨valid,f,req,⟨i,l⟩,⟨j,r⟩⟩
  refine ⟨answer xs,(answer xs).toNat + i,burden (answer xs) + j,(exact105 ..).mpr ?_⟩
  have ok := BookUnified.construct mode true true true true .deathFirst xs valid
  exact ⟨(BookUnified.decision ..).mpr ok,f,req,i,j,l,r,rfl,rfl⟩

theorem mixed (date : Bool) :
    together .author date 15 0 (asks []) [] .both 3 7 .document .demand 18 42 ∧
    ¬ together .author date 15 0 (asks []) [] .both 3 7 .document .demand 33 77 := by
  rw [←check_exact,←check_exact]
  cases date <;> decide

end Obligations.Audit.BookAnnex
