import Audit.BookFillBlockScope
import Audit.BookFillBankProgram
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


theorem block_program (tail : (k : X) → V k) (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (matchDoc : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (available : ∃ y, BookBankGap.possible bank gap q.reading y)
    (answers : grp.values) (legal : grp.valid terms q.reading src)
    (computed : grp.solved terms q.reading src answers)
    (added : List (Paragraph × Unit))
    (cover : ∀ j ∈ added, missing j.1 ∧ ∃ i, leader j.1 = grp.root i)
    (keys : List (Columns (BookBankGap.Field ⊕ (K ⊕ X)))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,added ++ thirtyFourRows,keys⟩ := by
  refine extend_program p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct bank gap T (grp.append answers tail) ok run before after ord cap link
    fault same bondOK sale act initial deal valid matchDoc allowed available added ?_ keys
  rintro files o read ⟨j,⟨⟩⟩ mem
  obtain ⟨miss,i,lead⟩ := cover _ mem
  change leader j = grp.root i at lead
  have need : afterIV (leader j) := lead.symm ▸ (grp.need i).1.1
  have key (l : Paragraph) (hl : afterIV l) (e : l = grp.root i) :
      ready (S l hl) terms files q.reading ∧ fits (S l hl) terms files q.reading o := by
    subst l
    have off := (grp.need i).1.2
    have offBank := (grp.need i).2
    have shift : S (grp.root i) hl = T (grp.root i) (grp.need i) := by
      unfold withTitle withBank insertGroup
      rw [dif_neg off,dif_neg offBank]
    rw [shift]
    unfold Block.add
    rw [inserted grp.root _ s grp.distinct]
    have sameValues : grp.read o = answers := funext (fun k => read (.inl k))
    exact ⟨grp.ready terms files q.reading src legal i,
      (grp.fit terms files q.reading src o).mpr (by rw [sameValues]; exact computed) i⟩
  exact later_row p q terms files b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m S o j miss need (key _ need lead).1 (key _ need lead).2

end Obligations.Audit.BookFill
