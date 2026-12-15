import Audit.BookPayersMatch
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

open BookTransferLog (account paid)
def aligned :=
  admitted ls cs i zs ∧ accepted ls cs ∧
  BookReconcileLog.reconciled mode date d court qs xs ys rs x c u v ∧
  ∃ ps, Legal ls cs ps ∧ extract i ps = zs ∧
    ∀ a, through a actual.cut → ∃ receipts,
      (account xs).returnsThrough a = .ok receipts ∧
      direct cs a i = 0 ∧ paid receipts = used ps a i

def validate :=
  screen ls cs i zs && inspect ls cs i zs && matchLog zs xs ys &&
    check mode date d court (merge xs ys) rs x c u v qs

theorem all105 (ord : CapitalSweep.Newest ls.reverse) :
    validate ls cs i zs mode date d court qs xs ys rs x c u v = true ↔
      aligned ls cs i zs mode date d court qs xs ys rs x c u v := by
  simp only [validate,Bool.and_eq_true,screen_iff,match_iff,BookReconcileLog.exact105]
  constructor
  · rintro ⟨⟨⟨ok,h⟩,eq⟩,joint⟩
    obtain ⟨ps,legal,ex⟩ := (inspect_iff ls cs i ok.1 zs).mp h
    refine ⟨ok,(capital ls cs ord).mpr ⟨ps,legal⟩,joint,ps,legal,ex,?_⟩
    intro a le
    obtain ⟨receipts,r,g⟩ := joint.1.2 a le
    exact ⟨receipts,r,outside cs a i ok.2.1,by rw [g,←eq a le,←ex,reading]⟩
  rintro ⟨ok,_,joint,ps,legal,ex,run⟩
  refine ⟨⟨⟨ok,(inspect_iff ls cs i ok.1 zs).mpr ⟨ps,legal,ex⟩⟩,?_⟩,joint⟩
  intro a le
  obtain ⟨entries,h,_,e⟩ := run a le
  obtain ⟨r,hr,v⟩ := joint.1.2 a le
  cases h.symm.trans hr
  rw [←ex,reading,←e,v]

end Obligations.Audit.BookPayers
