import Audit.BookDepositCutsShared
namespace Obligations.Audit.BookDepositCuts
open BookChoiceGroups PluralObligation SolidaryCreditors BookPriorityClaim BookCreditorCuts
open BookLodgeTrace Deposit
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def blank : BookSharedMatrix.Entry 1 2 := {bill with paid := fun _ _ => 0}
def causeFacts (cant : Bool) : Obstacles := ⟨cant,false,false,false,true,false⟩
def log (cant : Bool) (xs : Rows) : File :=
  ⟨.notary,.legal (causeFacts cant),10,20,xs,15,2⟩
def pendingLog := log true [(11,.creditorAsks),(12,.debtorAsks)]
def reversed := log true (pendingLog.events ++ [(13,.refundDebtor),(14,.notifyCreditor)])
def issued := log true [(11,.creditorAsks),(13,.payCreditor)]
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun entry => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0

theorem examples105 :
    (Sheet) blank pendingLog ∧ (Sheet) blank reversed ∧ (Sheet) bill issued ∧
    ¬ (Sheet) blank (log false []) ∧ ¬ (Sheet) bill reversed ∧ ¬ (Sheet) blank issued ∧
    ¬ (Sheet) blank (log true [(12,.debtorAsks),(11,.refundDebtor)]) ∧
    ¬ (Sheet) blank (log true [(12,.debtorAsks),(16,.refundDebtor)]) ∧
    ¬ (Sheet) blank (log true [(11,.creditorAsks),(12,.payCreditor),(13,.refundDebtor)]) ∧
    (Sheet) blank {pendingLog with basis := .contractualClause} ∧
    ¬ (Sheet) blank {pendingLog with venue := .court false} := by
  simp only [← decision105]
  decide

theorem boundary105 :
    ¬ (Sheet) blank (log false []) ∧
    (∃ ds, joint dates BookPriorityClaim.requests mainLog early ds ∧
      ∀ k, ¬ BookCreditorCuts.direct dates false 10 k ds) ∧
    (∃ q, calculate reversed = some q ∧ q.credited 9 = 0 ∧ q.credited 12 = 20 ∧
      q.credited 13 = 0 ∧ first (fun now => 10 ≤ now ∧ q.credited now = 0) 13) ∧
    (∀ now, seen issued.events now .refundDebtor ≠ true) ∧
    (internal 0 shares [(1,6)]).book.remaining = 4 := by
  obtain ⟨a,b,c,_⟩ := examples105 part objected intact yes seq
  obtain ⟨ds,m,e,_⟩ := conflict105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 pendingLog a
  obtain ⟨z,_,w⟩ := distribute105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] bill [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 issued c (by decide) shares [(1,6)]
  refine ⟨blocked105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 (log false []) (causeFacts false) rfl rfl,⟨ds,m,e⟩,?_,z,w.trans (by decide)⟩
  obtain ⟨q,u,r⟩ := return105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed b 13 (by decide)
  obtain ⟨d,v,_,_,find,_⟩ := balance105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed b blank (by simp)
  have eq := Option.some.inj (v.symm.trans u)
  subst d
  exact ⟨q,u,(r 9).trans (by decide),(r 12).trans (by decide),(r 13).trans (by decide),
    (find 13).mpr (by decide)⟩

end Obligations.Audit.BookDepositCuts
