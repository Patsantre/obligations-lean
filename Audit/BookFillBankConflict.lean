import Audit.BookFillBankTests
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
variable (bank : BookBankGap.Case) (gap : Option Int)
variable (s : Supply Id Party (bankFields Id Party V) afterBank)
local notation "A" => withBank bank gap s
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


def completeBook :=
  ∀ t, histories cut day t → ∀ js ks,
    completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks

theorem bank_required (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (all : completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap s) :
    bankOK bank gap = true := by
  obtain ⟨_,check⟩ := (thirtyFour_all p q terms b other c a out cut day amount x comparison
    u f closed hearing pool cash onDay d m g acct bank gap s ok run before after ord cap link
    fault same bondOK sale act initial deal valid).mp all
  obtain ⟨_,_,_,_,_,y,_,_,_,possible,_⟩ := check []
  exact (bankOK_exact _ _ q.reading).mpr ⟨y,possible⟩

theorem conflict105 (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) :
    ¬ completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct BookBankGap.unresolved (some (-6)) s := by
  intro all
  have required := bank_required p q terms b other c a out cut day amount x comparison
    u f closed hearing pool cash onDay d m g acct BookBankGap.unresolved (some (-6)) s
    ok run before after ord cap link fault same bondOK sale act initial deal valid all
  exact (show bankOK BookBankGap.unresolved (some (-6)) ≠ true by decide) required

theorem actual105 (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) :
    completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct BookBankGap.actual (some 17) s ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (compose32 p q b other c a cut x onDay d m g acct n z v
          (bankTail (BookBankGap.sheet ⟨17,33,0⟩ (0,0)) tail)) := by
  have fixed (y) : BookBankGap.possible BookBankGap.actual (some 17) q.reading y ↔
      y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) :=
    (BookBankGap.range_exact ..).trans
      ((BookBankGap.range_exact _ _ sarbash _).symm.trans (BookBankGap.actual_read y))
  unfold completeBook
  rw [thirtyFour_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct BookBankGap.actual (some 17) s ok run before after ord cap link
    fault same bondOK sale act initial deal valid]
  apply and_congr_right
  intro _
  constructor
  · intro test files
    obtain ⟨readyAll,n,bounds,z,v,y,t,w,h,possible,fit⟩ := test files
    rw [(fixed y).mp possible] at fit
    exact ⟨readyAll,n,bounds,z,v,t,w,h,fit⟩
  intro test files
  obtain ⟨readyAll,n,bounds,z,v,t,w,h,fit⟩ := test files
  exact ⟨readyAll,n,bounds,z,v,_,t,w,h,(fixed _).mpr rfl,fit⟩

end Obligations.Audit.BookFill
