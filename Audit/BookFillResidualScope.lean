import Audit.BookFillResidualMerge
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


def matchingPair (n : Nat) (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) :=
  ∃ l u, bankPair terms xs q.reading s l u ∧
    coherent32 p q terms xs b other c a cut x onDay d m g acct s n z v l u

theorem finish_rows (readyAll : allReady terms xs q.reading s) (seed : (k : X) → V k)
    (n : Nat) (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) :
    (∃ t, allFit terms xs q.reading s (compose32 p q b other c a cut x onDay d m g acct n z v t)) ↔
      matchingPair p q terms xs b other c a cut x onDay d m g acct s n z v := by
  constructor
  · rintro ⟨t,fit⟩
    obtain ⟨l,u,pair,agreement⟩ := (residual_rows _ _ _ _ readyAll _).mp fit
    exact ⟨l,u,pair,(merge32 p q terms xs b other c a cut x onDay d m g acct s n z v l u seed).mp
      ⟨t,agreement⟩⟩
  rintro ⟨l,u,pair,h⟩
  obtain ⟨t,agreement⟩ := (merge32 p q terms xs b other c a cut x onDay d m g acct s n z v l u seed).mpr h
  exact ⟨t,(residual_rows _ _ _ _ readyAll _).mpr ⟨l,u,pair,agreement⟩⟩

theorem all105_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    sameDocument p d m cut g ∧ Nonempty ((k : X) → V k) ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        matchingPair p q terms files b other c a cut x onDay d m g acct s n z v := by
  rw [thirtyTwo_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct s ok run before after ord cap link fault same bondOK sale act initial deal valid]
  constructor
  · rintro ⟨doc,test⟩
    obtain ⟨_,_,_,_,_,seed,_⟩ := test []
    refine ⟨doc,⟨seed⟩,fun files => ?_⟩
    obtain ⟨readyAll,n,bounds,z,v,t,w,h,fit⟩ := test files
    exact ⟨readyAll,n,bounds,z,v,w,h,
      (finish_rows p q terms files b other c a cut x onDay d m g acct s readyAll seed n z v).mp ⟨t,fit⟩⟩
  rintro ⟨doc,⟨seed⟩,test⟩
  refine ⟨doc,fun files => ?_⟩
  obtain ⟨readyAll,n,bounds,z,v,w,h,pair⟩ := test files
  obtain ⟨t,fit⟩ := (finish_rows p q terms files b other c a cut x onDay d m g acct s readyAll seed n z v).mpr pair
  exact ⟨readyAll,n,bounds,z,v,t,w,h,fit⟩

end Obligations.Audit.BookFill
