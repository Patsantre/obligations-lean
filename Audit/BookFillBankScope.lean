import Audit.BookFillBankGroup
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


theorem thirtyFour_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
        (y : BookBankGap.Field → Int) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        BookBankGap.possible bank gap q.reading y ∧
        allFit terms files q.reading s
          (compose32 p q b other c a cut x onDay d m g acct n z v (bankTail y tail)) := by
  rw [thirtyTwo_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct A ok run before after ord cap link fault same bondOK sale act initial deal valid]
  apply and_congr_right
  intro _
  constructor
  · intro test files
    obtain ⟨readyAll,n,bounds,z,v,t,w,h,fit⟩ := test files
    obtain ⟨possible,remaining⟩ := (bank_all_fit terms files q.reading bank gap _ s).mp fit
    refine ⟨(bank_all_ready _ _ _ _ _ _).mp readyAll,n,bounds,z,v,fun k => t (.inl k),fun k => t (.inr k),
      w,h,possible,?_⟩
    have eq : bankTail (V := V) (fun k => t (.inl k)) (fun k => t (.inr k)) = t := by
      funext i
      cases i <;> rfl
    rw [eq]
    exact remaining
  intro test files
  obtain ⟨readyAll,n,bounds,z,v,y,t,w,h,possible,fit⟩ := test files
  exact ⟨(bank_all_ready _ _ _ _ _ _).mpr readyAll,n,bounds,z,v,bankTail y t,w,h,
    (bank_all_fit terms files q.reading bank gap _ s).mpr ⟨possible,fit⟩⟩

theorem afterBank_fixed (j : Paragraph) (h : afterBank j) : LocalVariants.fixed j = true := by
  rcases residual_cases j h.1 with yes|rfl|rfl
  · exact yes
  · exact False.elim (h.2 ⟨false,rfl⟩)
  exact False.elim (h.2 ⟨true,rfl⟩)

def bankRemaining (j : Paragraph) := afterTitles j && LocalVariants.fixed j

theorem bankRemaining_exact (j : Paragraph) : bankRemaining j = true ↔ afterBank j := by
  rw [bankRemaining,Bool.and_eq_true,titles_exact]
  constructor
  · rintro ⟨h,fixed⟩
    refine ⟨h,?_⟩
    rintro ⟨(_|_),rfl⟩ <;> contradiction
  exact fun h => ⟨h.1,afterBank_fixed j h⟩

theorem count_bank :
    (ParagraphReview.paragraphs.filter fun n => bankRemaining (leader n)).length = 71 ∧
    (roots.filter bankRemaining).length = 57 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
