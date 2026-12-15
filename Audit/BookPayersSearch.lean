import Audit.BookPayersChoice
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (i : K) (zs : List (Slice K)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)

def decideCase :=
  validate ls cs i (chosen cs xs ys) mode date d court qs xs ys rs x c u v

theorem search105 (ord : CapitalSweep.Newest ls.reverse) :
    decideCase ls cs i mode date d court qs xs ys rs x c u v = true ↔
      ∃ plan, aligned ls cs i plan mode date d court qs xs ys rs x c u v := by
  unfold decideCase
  constructor
  · intro h
    exact ⟨_,(all105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord).mp h⟩
  rintro ⟨plan,h⟩
  rw [←all105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ord] at h
  simp only [validate,Bool.and_eq_true,screen_iff] at h ⊢
  obtain ⟨⟨⟨ad,ins⟩,log⟩,valid⟩ := h
  obtain ⟨ok,legal,matchOut⟩ := recast ls cs i plan xs ys ad ((inspect_iff ls cs i ad.1 plan).mp ins) log
  exact ⟨⟨⟨ok,(inspect_iff _ _ _ ad.1 _).mpr legal⟩,matchOut⟩,valid⟩

open BookAuthorArchive (fee)
open BookTransferLog (first second known compensation refund expense)
def auto (returns : List (Row String)) :=
  decideCase lines returns "т" mode date 15 (fee mode) [] [first,second]
    [compensation ⟨17,1⟩ 26,refund 12,expense] known 7 (.attributable .unjustifiedDemand) 3 12

def delayed : List (Row String) :=
  [⟨⟨17,1⟩,.principal,none,16⟩,⟨⟨15,1⟩,.principal,none,409⟩,⟨⟨16,1⟩,.surety,none,25⟩]

theorem automatic : accepted lines stages ∧ accepted lines delayed ∧
    auto mode date stages = true ∧ auto mode date delayed = false := by
  refine ⟨rfl,rfl,?_⟩
  cases mode <;> cases date <;> decide

end Obligations.Audit.BookPayers
