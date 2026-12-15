import Audit.BookUseJoint
import Audit.BookWireTests

namespace Obligations.Audit.BookUseTests
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookPayments BookReadings
open BookPaymentLiabilityTests BookSanctionTests BookLossTests BookLossReviewTests BookWireTests
open BookCurrency

def ratio : CurrencyClause.Rate := ⟨7,3,by decide,by decide⟩

def clause : Side → BookCurrency.Terms
  | .first => ⟨900,.conventional "А",.official,0,.exact,
      ⟨fun _ _ => .centralBank ratio,fun _ _ _ => .undetermined⟩⟩
  | .second => ⟨50,.conventional "Б",.byAgreement,0,.exact,
      ⟨fun _ _ => .missing,fun _ _ _ => .proven ⟨2,1,by decide,by decide⟩⟩⟩

def previous : Accounts sales := {opening with first := {costs := 30}}
def terms : WireTransferParagraphs.UseTerms :=
  ⟨0,.revised (some .agreement),fun _ => ⟨.common,none,some 35000,none⟩,.noClause,.agreedHalfUp⟩
def row : Row := ⟨1,.first,150⟩

theorem priced_open : ∀ i, priced w sarbash (clause i) i := by
  intro i
  cases i <;> rfl

theorem accrued : UseInterestConsistency.accrued (BookUse.input h previous terms row).history 1 =
    .ok 20 := rfl

theorem period : BookUse.ready w h previous terms row := ⟨rfl,rfl,rfl⟩

abbrev whole := BookUse.combined w c h start rs sarbash "просрочка" afterReview policy
  (cap false false) j losses clause previous terms row

theorem admissible : whole.admissible BookPaymentLiabilityTests.atDate :=
  ⟨⟨BookWireTests.admitted,rfl,priced_open⟩,rfl,period⟩

theorem simultaneous : ∃ out, Witness whole BookPaymentLiabilityTests.atDate out ∧
    (out.1.2 .first 1).outstanding = ⟨6000,7,by decide⟩ ∧
    (out.1.2 .first 2).outstanding = ⟨3000,7,by decide⟩ ∧
    out.2 = .ok (BookUse.result w row) ∧
    ((out.1.1.2 2).debt .first).principal = 1000 := by
  obtain ⟨out,v⟩ := BookUse.joint w c h start rs sarbash compiled "просрочка" afterReview policy
    (cap false false) j losses clause previous terms row _ admissible
  have details := ((Composition.witness_iff ..).mp v).2.2.2
  obtain ⟨z,e,eq,_⟩ := details 1
  obtain ⟨z',e',eq',_⟩ := details 2
  have one : z = ⟨⟨6000,7,by decide⟩,0⟩ := Except.ok.inj (e.symm.trans rfl)
  have two : z' = ⟨⟨3000,7,by decide⟩,0⟩ := Except.ok.inj (e'.symm.trans rfl)
  have v₀ := ((Composition.witness_iff ..).mp ((Composition.witness_iff ..).mp v).1).1
  have l := (bank_iff w c h sarbash afterReview _).mp ((Composition.witness_iff ..).mp v₀).2.1
  change z = out.1.2 .first 1 at eq
  change z' = out.1.2 .first 2 at eq'
  refine ⟨out,v,?_,?_,v.1.2.1.1,?_⟩
  · rw [← eq,one]
  · rw [← eq',two]
  · rw [WireBook.exact_balance w _ _ l]
    rfl

def missing := {terms with calendar := fun _ => ⟨.common,none,none,none⟩}
example : UseInterestConsistency.calculated (BookUse.input h previous missing row).history 1 =
    .error .rateMissing ∧ ¬ BookUse.ready w h previous missing row := by
  refine ⟨rfl,fun bad => ?_⟩
  have err : Except.error InterestForUse.Issue.rateMissing =
      Except.ok (InterestForUse.Account.mk row.side w.opening row.day) := bad.2.2
  contradiction

def indirect : BookCurrency.Terms := {clause .first with evidence :=
  ⟨fun _ _ => .unquotedWithCross ratio .one,fun _ _ _ => .undetermined⟩}
example : rate sarbash indirect = none ∧
    replay rs sarbash indirect .first 1 = .error .rateEvidenceMissing ∧
    priced w plenum54 indirect .first := ⟨rfl,rfl,rfl⟩

example : applyRows ⟨.rubles,⟨3,2,by decide,by decide⟩,.agreedHalfUp⟩
    ⟨.whole 3,0⟩ [1,2,4] = .ok ⟨0,2⟩ := rfl

end Obligations.Audit.BookUseTests
