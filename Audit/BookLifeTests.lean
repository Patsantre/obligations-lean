import Audit.BookLifeScope
namespace Obligations.Audit.BookLife
open BookFill.ChargeTests BookDiagnosis.Positive
open PersonalLiquidationConsistency (Sequence)
open Surety Surety.Change Surety.Deadline
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable (part objected intact yes : Bool) (seq : Sequence)
variable (m : Variant) (x : Option Nat) (gap : Option Int) (f : Facts) (qs : List Ask)

def strict := batch m x gap qs && qs.all (fun q => cap (result f q.1) == some q.2)

theorem strict_iff : strict m x gap f qs = true ↔
    identical (termsOf m) part objected intact yes seq x gap f (fun y n => (y,n) ∈ qs) := by
  rw [strict,Bool.and_eq_true,batch_iff part objected intact yes seq,List.all_eq_true]
  unfold identical
  constructor
  · exact fun h => ⟨h.1,fun y n mem => (beq_iff_eq _ _).mp (h.2 (y,n) mem)⟩
  exact fun h => ⟨h.1,fun q mem => (beq_iff_eq _ _).mpr (h.2 _ _ mem)⟩

theorem check_iff : check m x gap f qs = true ↔
    staged (termsOf m) part objected intact yes seq x gap f (fun y n => (y,n) ∈ qs) := by
  rw [finite_iff]
  exact exact105 part objected intact yes seq m x gap f qs

theorem stronger (t : BookSanctions.Terms String String) (ask : History → Nat → Prop)
    (h : identical t part objected intact yes seq x gap f ask) :
    staged t part objected intact yes seq x gap f ask := by
  rw [identical_iff] at h
  rw [staged_iff]
  exact ⟨h.1.1,fun y n r => ⟨h.2 y n r,(h.1.2.1 y n r).2⟩⟩

def fourth := {suit with atTime := ⟨4,0⟩}
def third : Facts := {duration := .fixed ⟨1,1,3,by decide⟩}
def split : List Ask := [([suit],400),([fourth],0)]

theorem collision :
    key [suit] = key [fourth] ∧ result third [suit] = .amount 400 ∧
    result third [fourth] = .amount 0 ∧
    strict .registered (some 16) none third split = false ∧
    check .registered (some 16) none third split = true := by
  refine ⟨rfl,rfl,rfl,?_⟩
  have a : (BookChronology.docket (BookFill.receive cappedOut 5 partialSale) endDate 8 500 [suit]).history = ⟨500,400,700,0⟩ := rfl
  have b : (BookChronology.docket (BookFill.receive cappedOut 5 partialSale) endDate 8 500 [fourth]).history = ⟨500,400,700,0⟩ := rfl
  simp [strict,check,split,emit,show result third [suit] = .amount 400 from rfl,
    show result third [fourth] = .amount 0 from rfl,cap,batch,offsetOK,bankOK,
    compatible,rows,least,BookEffective.check,BookEffective.assign,BookEffective.legal,
    key,issued,a,b]
  <;> decide

theorem different105 :
    staged (termsOf .registered) part objected intact yes seq (some 16) none third
      (fun y n => (y,n) ∈ split) ∧
    ¬ identical (termsOf .registered) part objected intact yes seq (some 16) none third
      (fun y n => (y,n) ∈ split) := by
  rw [← check_iff,← strict_iff,collision.2.2.2.1,collision.2.2.2.2]
  decide

theorem amendment :
    result {amendment := some (change 2400 false)} [suit] = .amount 500 ∧
    result {amendment := some (change 2400 true)} [suit] = .amount 400 ∧
    result {amendment := some (change 1600 false)} [suit] = .amount 200 :=
  ⟨rfl,rfl,rfl⟩

theorem successor :
    result {succession := .debtTransfer (transfer 6 6)} [suit] = .amount 400 ∧
    result {succession := .debtTransfer (transfer 6 7)} [suit] = .ended ∧
    result {succession := .debtTransfer (transfer 8 9)} [suit] = .awaiting ∧
    result {succession := .death 3 ⟨"Н",40,0⟩ true} [suit] = .amount 400 ∧
    result {succession := .reorganization 3 "Н"} [suit] = .amount 400 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem refused :
    result {refusals := [refusal 1000]} [suit] = .amount 0 ∧
    result {refusals := [refusal 999]} [suit] = .amount 400 ∧
    result {refusals := [refusal 1000 false]} [suit] = .amount 400 :=
  ⟨rfl,rfl,rfl⟩

theorem unresolved :
    result {} [{suit with atTime := endDate}] = .uncertain 0 500 ∧
    cap (.uncertain 0 500) = none ∧ cap .awaiting = none ∧ cap .ended = some 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookLife
