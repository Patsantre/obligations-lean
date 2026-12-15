import Audit.BookReconcileLogCompare
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open BookAuthorArchive (fee Queries)
open BookCoercion (Reading)
def clean : List Refund := [compensation ⟨17,1⟩ 26,refund 12,expense]
def compared (mode : Reading) (date : Bool) (ys : List Refund) (d : Int) (u v : Nat) :=
  reconciled mode date d (fee mode) [] [first,second] ys known 7
    (.attributable .unjustifiedDemand) u v

theorem agreement (mode : Reading) (date : Bool) (ys : List Refund)
    (h : restorationRows ys actual.cut = .ok clean) :
    result ys 15 = .ok (3,12,some 18) ∧ compared mode date ys 15 3 12 := by
  have k := transport mode date 15 (fee mode) [] ys known 7
    (.attributable .unjustifiedDemand) 3 12 clean h
  rw [k.1,compared,k.2,←exact105]
  refine ⟨rfl,?_⟩
  cases mode <;> cases date <;> decide

def small : List Refund := [compensation ⟨17,1⟩ 26,refund 10,expense]

theorem divergence (mode : Reading) (date : Bool) (ys : List Refund)
    (h : restorationRows ys actual.cut = .ok small) :
    result ys 10 = .ok (0,17,some 20) ∧
    ∀ court qs x c u v, ¬ reconciled mode date 10 court qs [first,second] ys known x c u v := by
  have k := transport mode date 10 (fee mode) [] ys known 7
    (.attributable .unjustifiedDemand) 0 17 small h
  rw [k.1]
  refine ⟨rfl,?_⟩
  intro court qs x c u v
  rw [(transport mode date 10 court qs ys known x c u v small h).2,←exact105]
  apply excludes
  exact rejected _ _ _ ⟨16,2⟩ 25 (.head _) (by decide) (by decide)

end Obligations.Audit.BookReconcileLog
