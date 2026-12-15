import Audit.BookReceiveRegisterHistories
namespace Obligations.Audit.BookReceiveRegister
open BookChoiceGroups ProperRecipient RecipientPayment BookReceipt
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def paper : Presentation := {basis := .simplePaperFromAgent,identityProvedOn := some 1}
def route (a : Authority) (d : Nat) (split : Bool) : Route :=
  ⟨⟨2,1500⟩,a,if split then [⟨4,500⟩,⟨3,700⟩,⟨d+2,300⟩]
    else [⟨3,1000⟩,⟨4,500⟩],
    by cases split <;> simp [total],
    by cases split <;> simp [List.forall_mem_cons]⟩

def sample (v : Version) : Case := (BookPartRegister.plain,v)
def base : Version := ⟨route .unauthorized 1 false,paper,some 1,true⟩
def split : Version := {base with route := route .unauthorized 1 true}
def earlier : Version := {base with route := route .unauthorized 0 true}
def former : Version :=
  {base with route := route (.formerPower false .neitherKnewNorShouldHaveKnown) 1 true}
def direct : Version := {base with papers := {paper with basis := .paperDirectFromCreditor}}
def prompt : Version := {base with papers := {paper with confirmedByCreditorOn := some 1}}
def originalCash : Version := ⟨cashRoute BookFill.ChargeTests.counter,paper,none,false⟩

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none

theorem examples105 :
    (Sheet) (sample base) [sample split] ∧ (Sheet) (sample earlier) [] ∧
    ¬ (Sheet) (sample base) [sample earlier] ∧ ¬ (Sheet) (sample base) [sample former] ∧
    ¬ (Sheet) (sample base) [sample direct] ∧ ¬ (Sheet) (sample direct) [sample prompt] ∧
    (Sheet) (sample originalCash) [] ∧
    ¬ (Sheet) (sample {base with route := route .authorized 1 false}) [] ∧
    (entry former 3).common = none ∧ (entry former 4).common = some 1500 ∧
    (entry base 1).notarial = true ∧ (entry direct 1).notarial = false ∧
    (entry base 1).waited = true ∧ (entry base 2).waited = false := by
  simp only [← decision105]
  decide

theorem later105 :
    ((Sheet) (sample former) [] ∧ ∃ k, 3 ≤ k ∧ ∀ w ∈ [sample former],
      ∀ d, k ≤ d → (entry w.2 d).common = some 1500) ∧
    ¬ ((Sheet) (sample former) [] ∧ ∀ w ∈ [sample former], ∀ d, (entry w.2 d).common ≠ none) := by
  constructor
  · exact (eventual105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      (sample former) [] true (12,15) none).mpr (by decide)
  intro h
  have no := (complete105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    (sample former) [] true (12,15) none).mp h
  exact no.2 rfl

end Obligations.Audit.BookReceiveRegister
