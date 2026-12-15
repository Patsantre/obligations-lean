import Audit.BookRevisitExample
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract aligned original consistentShares jointCheck)
open BookTransferLog (Back Refund Report through)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable (ls : List (RecoveryLine String)) (old new : List (Row String))
  (lock : String → Bool) (ps qs : List (Posting String))
  (mode : Reading) (date : Bool) (d : Int) (court : Nat) (questions : Queries)
  (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

theorem screen :
    archive 15 5 19 = returns ∧
    diagnose loans (archive 5 5 21) protect prior = .unchanged ∧
    diagnose loans (archive 15 5 21) protect prior = .reassigned ∧
    diagnose loans (archive 15 5 21) (fun _ => true) prior = .protectedConflict ∧
    diagnose loans (archive 15 11 21) protect prior = .infeasible ∧
    ceiling loans returns prior ⟨18,2⟩ "д" = 5 := by decide

theorem limits (n m : Nat) : eligible (archive n m 21) := by
  change eligible (entered ⟨⟨18,2⟩,⟨20,1⟩,.principal,"д",n⟩ ::
    entered ⟨⟨19,1⟩,⟨21,1⟩,.principal,"е",m⟩ :: returns)
  simp [eligible,entered,returns,List.filterMap]
  decide

theorem sequence (n m : Nat) :
    increasing returns [archive n m 20] (archive n m 21) :=
  ⟨onset ..,grows returns actual.cut ⟨20,1⟩ ⟨21,1⟩ (by decide) (more n m)⟩

theorem preserved105 :
    ∃ out, example105 mode date (archive 15 5 21) out ∧
      preserves protect prior out ∧ used out ⟨18,1⟩ "д" = 15 ∧
      used out ⟨18,1⟩ "е" = 10 := by
  let out := repair loans (archive 15 5 21) protect (repair loans (archive 15 5 20) protect prior)
  have e : follow loans (archive 15 5 21) protect [archive 15 5 20] prior = some out := by rfl
  have yes := revised105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ newest (limits 15 5)
    (show protect "т" = true by rfl) _ (sequence 15 5) (old105 mode date) e
  exact ⟨out,yes.1,yes.2,rfl,rfl⟩

end Obligations.Audit.BookRevisit
