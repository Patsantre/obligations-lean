import Audit.BookFillGuaranteeRead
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
variable {K : Type} [DecidableEq K] (grp : Block K) (src : grp.Source)
variable (s : Supply Id Party (grp.fields Id Party V) grp.remaining)
local notation "T" => grp.add src s
local notation "A" => withBank bank gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem block_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (answers : grp.values) (legal : grp.valid terms q.reading src)
    (computed : grp.solved terms q.reading src answers) :
    completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap T ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
        (y : BookBankGap.Field → Int) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        BookBankGap.possible bank gap q.reading y ∧
        allFit terms files q.reading s
          (compose32 p q b other c a cut x onDay d m g acct n z v (bankTail y (grp.append answers tail))) := by
  unfold completeBook
  rw [thirtyFour_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct bank gap T ok run before after ord cap link fault same bondOK sale act initial deal valid]
  apply and_congr_right
  intro _
  constructor
  · intro test files
    obtain ⟨readyAll,n,bounds,z,v,y,t,w,h,possible,fit⟩ := test files
    obtain ⟨solved,remaining⟩ := (grp.fit_all terms files q.reading src _ s).mp fit
    refine ⟨(grp.ready_all terms files q.reading src s legal).mp readyAll,n,bounds,z,v,y,
      fun k => t (.inr k),w,h,possible,?_⟩
    have eq : grp.append (V := V) answers (fun k => t (.inr k)) = t := by
      funext i
      cases i with
      | inl k => exact congrFun (grp.unique terms q.reading src legal _ _ computed solved) k
      | inr k => rfl
    rw [eq]
    exact remaining
  intro test files
  obtain ⟨readyAll,n,bounds,z,v,y,t,w,h,possible,fit⟩ := test files
  exact ⟨(grp.ready_all terms files q.reading src s legal).mpr readyAll,n,bounds,z,v,y,
    grp.append answers t,w,h,possible,(grp.fit_all terms files q.reading src _ s).mpr ⟨computed,fit⟩⟩

end Obligations.Audit.BookFill
