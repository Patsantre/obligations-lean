import Audit.BookFillPathLegal
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open ClaimTransfer DebtAssumption
variable {P : Type} [DecidableEq P]
variable (path : DebtPath P) (price : BookDeposit.Ledger P) (j : BookCash.Attempt String P)
local notation "U" => path.change
local notation "E" => path.estate
local notation "B" => path.running
local notation "D" => path.decision
variable (t : BookReadings.Terms) (r : Profile)
local notation "J" => pathBlock P
local notation "I" => pathRows path price j

def pathOutcome (y : (J).values) :=
  y .move = D ∧ AssumedCreditJournal.accounted B ∧
  (y .defence).2 = ((B).account.remaining,(U).amount) ∧
  (∀ obj, (pathFile path).canInvoke (U).incoming obj (U).cut (U).known = .ok ((y .defence).1 obj)) ∧
  (∀ n effect,
    (pathFile path).setoff path.debtor (defenceInput path).counter n effect (U).cut (U).known =
      .ok ⟨.notADebtor,(B).account.remaining,(U).amount⟩ ∧
    (pathFile path).setoff (U).incoming (defenceInput path).counter n effect (U).cut (U).known =
      .ok ⟨.belongsToAnother,(B).account.remaining,(U).amount⟩) ∧
  (∀ duty, (y .act).2 = .ok (some duty) → duty.debtor = (U).incoming ∧
    duty.creditor = path.holder ∧ duty.content = (U).content) ∧
  (y .heir).1 = ⟨.passed,[⟨(E).heir,.estate (E).value⟩],some (E).occurred⟩ ∧
  (∀ votes, ({(estateInput path).ledger with assents := votes}).balance (E).cut (E).known (fun _ n => n) =
    (y .heir).2.2 (fun _ n => n)) ∧
  (y .contract).1.status = .invalid ∧ (y .contract).2 = (.originalOnly,false)

theorem path_read (ok : PathOK path) (attempt : AttemptOK price j) (y : (J).values)
    (computed : Block.solved t r J I y) : pathOutcome path y := by
  have eq := AssumedForeignSetoff.decision_at_cut (pathFile path) (U).cut (U).known B D ok.posted
  have transfer : D = y .move :=
    Except.ok.inj (eq.symm.trans ((computed .move).2 () () (.decision _) rfl))
  have defence := (computed .defence)
  have heir := computed .heir
  have contract := computed .contract
  refine ⟨transfer.symm,AssumedCreditJournal.atTime_accounted (pathFile path) _ _ _ _ ok.posted,
    defence.1.2,fun obj => defence.2 (0,false) obj (.objection _) rfl,
    fun n effect => AssumedDefenceConsistency.old_claim (defenceInput path) n effect (U).cut (U).known
      (path_legal path price j t r ok attempt .defence),
    (computed .act).1.2.2,?_,fun votes => heir.2 votes (0,0,fun _ n => n) (.balance _) rfl,?_,contract.1.2⟩
  · rw [heir.1.1]
    exact if_neg (by change ¬ (E).cut.before (E).occurred = true; rw [ok.occurred]; decide)
  rw [contract.1.1]
  rfl

end Obligations.Audit.BookFill
