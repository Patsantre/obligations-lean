import Audit.BookClaimRevisedBank
namespace Obligations.Audit.BookClaimRevisedPlan
open BookDoubt
open BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion
variable (mode : Reading)
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  revised (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (job mode))

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (branch : BookBankGap.Case) (delta : Int)
local notation "A" => withBank branch (some delta) T

variable (other day amount cash : Nat) (d : Distribution) (acct : Collection String String d)
local notation "S" => withTitle limited d provedIV 5 endDate enteredIV acct A
local notation "Cells" => (plus limited 1500 other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) both cash (withIV limited 1500 endDate d provedIV S))))))
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) Cells
local notation "R" => refsAt (location limited endDate day D)
local notation "W" => whole limited (receive cappedOut 5 d) 1500 1500 other endDate day amount D
local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "View" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))


def consistent (o : Output) :=
  BookBankGap.possible branch (some delta) sarbash (bankAt o) ∧
    let ans := Block.read K o
    sharedBalance groupCase (fun i => ans (.inl (.inl (.inl (.inr i))))) ∧
    (∀ claim, ans (.inl (.inl (.inl (.inr .personal)))) claim ↔
      BookParties.right (BookParties.groupRelation groupCase) (BookParties.query claim) ∧
        (SeveralDebtors.record groupCase.facts (groupCase.group.parties.member groupCase.affected)
          groupCase.event claim.respondent).PassesTwoChecks) ∧
    checkedWork mode (fun i => ans (.inl (.inl (.inr i)))) ∧
    (∀ p, (ans (.inl (.inl (.inr .retained)))).2 ("К","Д",p) →
       ans (.inl (.inl (.inr .choice))) = some p ∧
       ans (.inl (.inl (.inr .substitute))) ≠ some p)


local notation "BankView" => fun o : Output => fun i : GKey =>
  Block.read K o (.inl (.inl (.inl (.inl (.inl (.inl i))))))
def fullFields (o : Output) :=
  consistent mode part objected intact yes seq branch delta o ∧
  Block.solved Terms₀ sarbash (guarantee String) revised ((BankView) o) ∧
  Block.solved Terms₀ sarbash (guarantee String)
    (guaranteeSource (L over) "кандидат" snd2.review P) ((BankView) o)

theorem revisedFields (xs : Lawsuits String String) (o : Output)
    (h : allFit Terms₀ xs sarbash Cells o) :
    fullFields mode part objected intact yes seq branch delta o := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank at h
  have timing := tailOne (tailOne h)
  have charges := tailOne (tailOne (tailOne timing))
  have actor := tailOne (tailOne (tailOne charges))
  have saleRows := tailOne (tailOne actor)
  have title := tailOne (tailOne (tailOne (tailOne saleRows)))
  obtain ⟨bankOK,tail⟩ := (bank_all_fit Terms₀ xs sarbash branch (some delta) o T).mp (tailGroup title)
  have sol := ((Block.fit_all Terms₀ xs sarbash K C o (closeRows F K (till_last groupCase counter))).mp tail).1

  have updated : Block.solved Terms₀ sarbash (guarantee String) revised ((BankView) o) :=
    fun i => sol (.inl (.inl (.inl (.inl (.inl (.inl i))))))
  refine ⟨?_,updated,(preserved _).mpr updated⟩
  let ans := Block.read K o
  let group : Block.values (groupBlock groupCase) := fun i => ans (.inl (.inl (.inl (.inr i))))
  have gs : Block.solved Terms₀ sarbash (groupBlock groupCase) (groupSource groupCase)
      group := fun i => sol (.inl (.inl (.inl (.inr i))))
  have ws : Block.solved Terms₀ sarbash (workBlock String) (workSource (job mode))
      ((View) o) := fun i => sol (.inl (.inl (.inr i)))
  refine ⟨bankOK,shared_balance _ _ _ _ gs,BookParties.matches_after_checks _ _ _ _ gs,
    amounts_exact mode _ ws,?_⟩
  intro p hp
  have wc := work_read (job mode) Terms₀ sarbash _ (BookCoercion.valid mode) ws
  have hx := BookRemedies.remedy_scope _ _ wc p
  have hs : (job mode).file.seller = "К" := by cases mode <;> rfl
  have hb : (job mode).file.buyer = "Д" := by cases mode <;> rfl
  rw [hs,hb] at hx
  exact ⟨(hx.1.mp hp).1,hx.2 hp⟩

theorem range105 (hs : Realized limited Q Terms₀ cappedOut endDate day amount both cash 5 d)
    (hd : ResaleOK limited d provedIV 5 endDate) (hv : TitleOK limited d provedIV endDate enteredIV acct)
    (hm : sameDocument limited d provedIV endDate enteredIV)
    (good : BookBankGap.passes branch delta = true) :
    works R (BookColumns.plan R W) (histories endDate day) sarbash := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have legal := dataReady mode
  obtain ⟨y,h⟩ := Block.exists_solution _ _ _ _ legal
  have main := close_exact limited Q Terms₀ 1500 other c 1500 cappedOut endDate day amount (some 16) 40
    staff (evidence true) none ordinary both cash 5 d provedIV enteredIV acct
    branch (some delta) K C F (till_last groupCase counter)
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) hs staff_valid (by unfold balancedBefore; decide) hd hv
    y legal (finish_ok part objected intact yes seq) h
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  rw [all_paragraphs (location limited endDate day D)]
  exact main.mpr ⟨hm,allowed,good⟩

end Obligations.Audit.BookClaimRevisedPlan
