import Audit.BookFillResidualPin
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
variable (s : Supply Id Party (titleFields Id Party V) afterTitle)
local notation "S" => withTitle p d m onDay cut g acct s
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem all105_pairs (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (seed : (i : X) → V i) (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
    (award : accepted q x z) (interestOK : Witness (DefaultInterestConsistency.model Id Party) q.interest v) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ left right : List (ResidualSheet Id Party V),
        (∀ l u, bankPair terms files q.reading s l u ↔ l ∈ left ∧ u ∈ right) ∧
        ∃ l ∈ left, ∃ u ∈ right,
          checkPair p q terms files b other c a out cut day amount x onDay d m g acct s z v l u seed := by
  rw [all105_exact p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct s ok run before after ord cap link fault same bondOK sale act initial deal valid]
  constructor
  · rintro ⟨doc,_,test⟩
    refine ⟨doc,fun files => ?_⟩
    obtain ⟨readyAll,n,bounds,y,w,ay,iw,l,t,pair,coherent⟩ := test files
    have eq : y = z := BookSanctions.unique q ay.1 award.1 (ay.2.trans award.2.symm)
    have ev : w = v := iw.1.1.trans interestOK.1.1.symm
    subst y
    subst w
    obtain ⟨left,right,options⟩ := finite_pairs _ _ _ _ readyAll
    obtain ⟨hl,ht⟩ := (options l t).mp pair
    exact ⟨readyAll,left,right,options,l,hl,t,ht,
      (checkPair_exact p q terms files b other c a out cut day amount x onDay d m g acct s z v l t seed).mpr
        ⟨n,bounds,coherent⟩⟩
  rintro ⟨doc,test⟩
  refine ⟨doc,⟨seed⟩,fun files => ?_⟩
  obtain ⟨readyAll,left,right,options,l,hl,t,ht,h⟩ := test files
  obtain ⟨n,bounds,coherent⟩ :=
    (checkPair_exact p q terms files b other c a out cut day amount x onDay d m g acct s z v l t seed).mp h
  exact ⟨readyAll,n,bounds,z,v,award,interestOK,l,t,(options l t).mpr ⟨hl,ht⟩,coherent⟩

end Obligations.Audit.BookFill
