import Audit.BookFillResidualScope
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

variable (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
  (l u' : ResidualSheet Id Party V)
local notation "P" => requiresValue terms xs q.reading s l u'
local notation "Y" => summaryOf B cut day xs
local notation "C" => fun n => compose32 p q b other c a cut x onDay d m g acct n z v (V := V)

def survivor : Columns X := .inl .surviving

theorem locked : ¬ ∃ i : X, freeColumn i = survivor := by
  rintro ⟨i,h⟩
  cases h

theorem onlySurvivor (i j : Nat) (t : (k : X) → V k) (k : Columns X) (h : k ≠ survivor) :
    (C) i t k = (C) j t k := by
  rcases k with (k|k)
  · cases k <;> first | rfl | exact False.elim (h rfl)
  cases k <;> rfl

def checkPair (seed : (i : X) → V i) :=
  (∀ k w y, P k w → P k y → w = y) ∧
  (∀ k w, P k w → (¬ ∃ i, freeColumn i = k) → k ≠ survivor → (C) 0 seed k = w) ∧
  ∀ w, P survivor w → ∃ n, w = some n ∧ lo amount Y ≤ n ∧ n ≤ hi amount Y

theorem checkPair_exact (seed : (i : X) → V i) :
    checkPair p q terms xs b other c a out cut day amount x onDay d m g acct s z v l u' seed ↔
      ∃ n, (lo amount Y ≤ n ∧ n ≤ hi amount Y) ∧
        coherent32 p q terms xs b other c a cut x onDay d m g acct s n z v l u' := by
  constructor
  · rintro ⟨unique,core,amt⟩
    have pick : ∃ n, (lo amount Y ≤ n ∧ n ≤ hi amount Y) ∧
        ∀ w, P survivor w → some n = w := by
      by_cases existsPin : ∃ w, P survivor w
      · obtain ⟨w,hw⟩ := existsPin
        obtain ⟨n,e,bounds⟩ := amt w hw
        exact ⟨n,bounds,fun y hy => e.symm.trans (unique _ _ _ hw hy)⟩
      exact ⟨_,(range cut day amount Y _).mp (endpoints cut day amount Y (summary_ok B cut day xs).2).1,
        fun w h => False.elim (existsPin ⟨w,h⟩)⟩
    obtain ⟨n,bounds,val⟩ := pick
    refine ⟨n,bounds,unique,?_⟩
    intro k w hw frozen t
    by_cases h : k = survivor
    · subst k
      exact val w hw
    exact (frozen32 p q b other c a cut x onDay d m g acct n z v t seed k frozen).trans
      ((onlySurvivor p q b other c a cut x onDay d m g acct z v n 0 seed k h).trans (core k w hw frozen h))
  rintro ⟨n,bounds,unique,core⟩
  refine ⟨unique,?_,fun w hw => ⟨n,(core survivor w hw locked seed).symm,bounds⟩⟩
  intro k w hw frozen h
  exact (onlySurvivor p q b other c a cut x onDay d m g acct z v 0 n seed k h).trans (core k w hw frozen seed)

end Obligations.Audit.BookFill
