import Audit.BookFillActorWindow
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
variable (s : Supply Id Party (accountFields Id Party V) afterActor)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed s))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


variable (tail : (k : X) → V k) (n : Nat)

def sixteen (z : BookSanctions.Result) :=
  ∃ v, let o := fullRecord p b other c a n (extras q x v (output z (episodeTail q tail)))
       (twelve p q terms xs b other c a out cut day amount o ∧
       fits (offsetItem q x comparison (actorKind Id Party V)) terms xs q.reading o) ∧
       attribution q terms xs u f closed o

local notation "J" => sixteen p q terms xs b other c a out cut day amount x comparison u f closed tail n

theorem sixteen_exact (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (fault : faultOK q f closed) (z : BookSanctions.Result) :
    J z ↔ connected q u f closed ∧ aligned p q b ∧
      (lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)) ∧
      accepted q x z := by
  rw [← thirteen_exact p q terms xs b other c a out cut day amount x comparison
    (episodeTail q tail) n ok ord lastOK z]
  constructor
  · rintro ⟨v,h,attr⟩
    exact ⟨((actor_fit _ _ _ _ _ _ _ fault).mp attr).1,v,h⟩
  rintro ⟨link,v,h⟩
  exact ⟨v,h,(actor_fit _ _ _ _ _ _ _ fault).mpr ⟨link,rfl⟩⟩

theorem sixteen_test (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (act : actorOK q u) (fault : faultOK q f closed) (link : connected q u f closed)
    (same : aligned p q b) (allowed : BookSanctions.allowed q x)
    (bounds : lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs))
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option (Option X))))) :
    passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day xs,sixteenRows,keys⟩ := by
  obtain ⟨z,w⟩ := (BookSanctions.extend q ok x).mpr allowed
  obtain ⟨v,⟨h,line⟩,attr⟩ := (sixteen_exact p q terms xs b other c a out cut day amount x comparison
    u f closed tail n ok ord lastOK fault z).mpr ⟨link,same,bounds,w⟩
  have rows := sixteen_rows p q terms xs b other c a out cut day amount x comparison u f closed s
    ok ord lastOK act fault _ h line attr
  exact BookColumns.subset R W _ _ _ _ (fun i m => (rows i m).1) (fun i m => (rows i m).2) keys

end Obligations.Audit.BookFill
