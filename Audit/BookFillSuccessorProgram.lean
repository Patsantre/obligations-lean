import Audit.BookFillSuccessorWindow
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
variable (s : Supply Id Party (ivFields Id Party V) afterIV)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m s))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D

variable (tail : (k : X) → V k)
local notation "E" => extendIV p b cut d m tail
local notation "A" => afterReceipt p q terms xs b other c a out cut day amount x comparison u f closed hearing pool cash onDay d

def jointIV (n : Nat) (report : LedgerIV Id Party) :=
  ∃ z v, let o := fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E))))
         (((twelve p q terms xs b other c a B cut day amount o ∧
           fits (offsetItem q x comparison (actorKind Id Party (saleKind (successorValue Id Party V)))) terms xs q.reading o) ∧
           attribution q terms xs u f closed o) ∧
           fits (bondItem p hearing (successorValue Id Party V)) terms xs q.reading o ∧
           fits (saleItem p B pool cash (successorValue Id Party V)) terms xs q.reading o) ∧
         fitsIV p terms xs b d m cut q.reading o ∧ recordedIV o = report

local notation "J" => jointIV p q terms xs b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m tail

theorem jointIV_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (allowed : BookSanctions.allowed q x) (n : Nat) (report : LedgerIV Id Party) :
    J n report ↔
      (lo amount (summaryOf B cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf B cut day xs)) ∧
      report = ledgerIV p b d m cut := by
  rw [← receipt_exact p q terms xs b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d E ok run before after ord cap link fault same bondOK sale allowed]
  constructor
  · rintro ⟨z,v,h,iv,e⟩
    exact ⟨⟨z,v,h⟩,e.symm.trans ((iv_fit _ _ _ _ _ _ _ _ _ _ deal cap).mp iv).2.2.2⟩
  rintro ⟨⟨z,v,h⟩,rfl⟩
  exact ⟨z,v,h,(iv_fit _ _ _ _ _ _ _ _ _ _ deal cap).mpr
    ⟨credit_exact p q terms b a out cut day amount pool cash onDay d run before after initial sale,rfl,rfl,rfl⟩,rfl⟩

theorem twentySeven_program (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (allowed : BookSanctions.allowed q x)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option (Option (Option (SuccessorKey ⊕ X))))))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,twentySevenRows,keys⟩ := by
  intro files
  let t := summaryOf B cut day files
  have bounds := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok B cut day files).2).1
  obtain ⟨z,v,⟨⟨⟨h,line⟩,attr⟩,bond,paid⟩,iv,_⟩ := (jointIV_exact p q terms files b other c a
    out cut day amount x comparison u f closed hearing pool cash onDay d m tail ok run before after
    ord cap link fault same bondOK sale initial deal allowed (lo amount t) (ledgerIV p b d m cut)).mpr ⟨bounds,rfl⟩
  have rows := twentySeven_rows p q terms files b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m s ok ord (last p out a b run before after) act fault deal _ h line attr bond paid iv
  exact BookColumns.subset R W _ _ _ _ (fun i mem => (rows i mem).1) (fun i mem => (rows i mem).2) keys

end Obligations.Audit.BookFill
