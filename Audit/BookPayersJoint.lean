import Audit.BookPayersHistory
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)

open BookTransferLog (Back Refund Report merge check)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
open BookUnified (contribution)
variable (i : K) (id : String) (mode : Reading) (date : Bool) (d : Int) (court : Nat)
  (qs : Queries) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

def integrated :=
  accepted ls cs ∧
  (∃ ps, Legal ls cs ps ∧ received ps .principal i = contribution ∧
    received ps .surety i = 0 ∧ history t i id ps ∧ ∀ a, direct cs a i = 0) ∧
  BookReconcileLog.reconciled mode date d court qs (projectionRow t id) ys rs x c u v

def verify :=
  test ls cs t i contribution 0 &&
  check mode date d court (merge (projectionRow t id) ys) rs x c u v qs

theorem exact105 (ord : CapitalSweep.Newest ls.reverse) (batch : singleDate cs t)
    (m : i ∈ ids ls cs) (unmarked : i ∉ cs.filterMap Reimbursement.demand) :
    verify ls cs t i id mode date d court qs ys rs x c u v = true ↔
      integrated ls cs t i id mode date d court qs ys rs x c u v := by
  rw [verify,Bool.and_eq_true,test_iff _ _ _ batch i m,BookReconcileLog.exact105]
  constructor
  · rintro ⟨⟨ps,legal,p,s⟩,h⟩
    exact ⟨(capital ls cs ord).mpr ⟨ps,legal⟩,⟨ps,legal,p,s,coincide _ _ _ batch i id ps legal p s,
      fun a => outside cs a i unmarked⟩,h⟩
  rintro ⟨_,⟨ps,legal,p,s,_⟩,h⟩
  exact ⟨⟨ps,legal,p,s⟩,h⟩

theorem every105 (batch : singleDate cs t) (m : i ∈ ids ls cs)
    (ok : integrated ls cs t i id mode date d court qs ys rs x c u v) :
    fixed ls cs t i = true ↔
      ∀ ps, Legal ls cs ps → received ps .principal i = contribution ∧
        received ps .surety i = 0 ∧ history t i id ps := by
  rw [fixed_iff _ _ _ batch i m]
  obtain ⟨_,⟨ps,h,p,s,_⟩,_⟩ := ok
  constructor
  · rintro ⟨a,b,_,all⟩ qs valid
    obtain ⟨rfl,rfl⟩ := all _ _ ⟨ps,h,p,s⟩
    obtain ⟨u1,u2⟩ := all _ _ ⟨qs,valid,rfl,rfl⟩
    exact ⟨u1,u2,coincide _ _ _ batch _ _ _ valid u1 u2⟩
  intro all
  refine ⟨_,_,⟨ps,h,p,s⟩,?_⟩
  rintro _ _ ⟨qs,valid,rfl,rfl⟩
  exact ⟨(all qs valid).1,(all qs valid).2.1⟩

end Obligations.Audit.BookPayers
