import Audit.BookFillBondWindow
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
variable (s : Supply Id Party (saleFields Id Party V) afterSale)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing out pool cash s)))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

variable (tail : (k : X) → V k) (n : Nat) (y : Option Surety.Distribution)

def twentyOne (z : BookSanctions.Result) :=
  ∃ v, let o := fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail y tail))))
       ((twelve p q terms xs b other c a out cut day amount o ∧
       fits (offsetItem q x comparison (actorKind Id Party (saleKind V))) terms xs q.reading o) ∧
       attribution q terms xs u f closed o) ∧
       fits (bondItem p hearing V) terms xs q.reading o ∧ fits (saleItem p out pool cash V) terms xs q.reading o

local notation "J" => twentyOne p q terms xs b other c a out cut day amount x comparison u f closed hearing pool cash tail n y

theorem twentyOne_exact (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (fault : faultOK q f closed) (z : BookSanctions.Result) :
    J z ↔ heard p hearing = .ok b ∧ bookBalance p out = .ok pool ∧ y = payout terms pool cash q.reading ∧
      connected q u f closed ∧ aligned p q b ∧
      (lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)) ∧
      accepted q x z := by
  rw [← sixteen_exact p q terms xs b other c a out cut day amount x comparison
    u f closed (saleTail y tail) n ok ord lastOK fault z]
  constructor
  · rintro ⟨v,h,bond,sale⟩
    obtain ⟨poolOK,e⟩ := (sale_fit _ _ _ _ _ _ _ _ _ _ _ _ _ lastOK).mp sale
    exact ⟨(bond_fit ..).mp bond,poolOK,e,v,h⟩
  rintro ⟨bond,poolOK,e,v,h⟩
  exact ⟨v,h,(bond_fit ..).mpr bond,(sale_fit _ _ _ _ _ _ _ _ _ _ _ _ _ lastOK).mpr ⟨poolOK,e⟩⟩

theorem twentyOne_test (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (act : actorOK q u) (fault : faultOK q f closed) (link : connected q u f closed)
    (same : aligned p q b) (allowed : BookSanctions.allowed q x)
    (bounds : lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs))
    (bondOK : heard p hearing = .ok b) (poolOK : bookBalance p out = .ok pool)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option (Option (Option X)))))) :
    passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day xs,twentyOneRows,keys⟩ := by
  obtain ⟨z,w⟩ := (BookSanctions.extend q ok x).mpr allowed
  obtain ⟨v,⟨⟨h,line⟩,attr⟩,bond,sale⟩ := (twentyOne_exact p q terms xs b other c a out cut day amount
    x comparison u f closed hearing pool cash tail n (payout terms pool cash q.reading)
    ok ord lastOK fault z).mpr ⟨bondOK,poolOK,rfl,link,same,bounds,w⟩
  have rows := twentyOne_rows p q terms xs b other c a out cut day amount x comparison u f closed
    hearing pool cash s ok ord lastOK act fault _ h line attr bond sale
  exact BookColumns.subset R W _ _ _ _ (fun i m => (rows i m).1) (fun i m => (rows i m).2) keys

end Obligations.Audit.BookFill
