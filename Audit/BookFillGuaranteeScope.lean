import Audit.BookFillGuaranteeProgram
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (hearing : Surety.Hearing Id Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale Id Party)
variable (g : DealFacts Id Party) (acct : Collection Id Party d)
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
variable (ex : IndependentGuarantee.Examination.Report String Party)
  (pause : IndependentGuarantee.GuaranteeResponse.Suspension String)
variable (loss : Nat) (proved : Option Shares) (limitLoss : loss ≤ l.contract.paid)
  (proof : ∀ sh, proved = some sh → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss sh)
  (gap : Option Int)
local notation "G" => guarantee Party
local notation "H" => guaranteeSource l candidate ex pause
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
variable (s : Supply Id Party (Block.fields (guarantee Party) Id Party V) (Block.remaining (guarantee Party)))
local notation "T" => Block.add G H s
local notation "A" => withBank L gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem fortyFour_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause) :
    ∃ tr : Block.answer G .assign, tr ≠ .ok .transferred ∧
    (completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct L gap T ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
        (y : BookBankGap.Field → Int) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        BookBankGap.possible L gap q.reading y ∧
        allFit terms files q.reading s
          (compose32 p q b other c a cut x onDay d m g acct n z v (bankTail y (Block.append G (gValues l tr) tail)))) := by
  obtain ⟨legal,tr,blocked,computed⟩ := guarantee_read l candidate rates award ex pause terms q.reading checked clause recorded
  exact ⟨tr,blocked,block_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct L gap G H s ok run before after ord cap link
    fault same bondOK sale act initial deal valid (gValues l tr) legal computed⟩

def gLeft (j : Paragraph) := bankRemaining j && match j with
  | ⟨.security,⟨12,_⟩⟩ | ⟨.security,⟨14,_⟩⟩ | ⟨.security,⟨15,_⟩⟩ | ⟨.security,⟨16,_⟩⟩
  | ⟨.security,⟨17,_⟩⟩ | ⟨.security,⟨20,_⟩⟩ | ⟨.security,⟨22,_⟩⟩ | ⟨.security,⟨23,_⟩⟩ => false
  | _ => true

theorem gLeft_exact (P : Type) [DecidableEq P] (j : Paragraph) :
    gLeft j = true ↔ (guarantee P).remaining j := by
  rw [gLeft,Bool.and_eq_true,bankRemaining_exact]
  apply and_congr_right
  intro _
  change _ ↔ ¬ ∃ i, gRoot i = j
  constructor
  · rintro pass ⟨i,rfl⟩
    cases i <;> contradiction
  intro off
  split
  · exact False.elim (off ⟨.call,rfl⟩)
  · exact False.elim (off ⟨.revision,rfl⟩)
  · exact False.elim (off ⟨.assign,rfl⟩)
  · exact False.elim (off ⟨.release,rfl⟩)
  · exact False.elim (off ⟨.packet,rfl⟩)
  · exact False.elim (off ⟨.hold,rfl⟩)
  · exact False.elim (off ⟨.ending,rfl⟩)
  · exact False.elim (off ⟨.cover,rfl⟩)
  rfl

theorem count_guarantee :
    (guaranteeRows ++ thirtyFourRows).length = 44 ∧
    (ParagraphReview.paragraphs.filter fun n => gLeft (leader n)).length = 61 ∧
    (roots.filter gLeft).length = 49 := ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookFill
