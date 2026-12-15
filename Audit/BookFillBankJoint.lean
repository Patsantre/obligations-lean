import Audit.BookFillBankProgram
import Audit.BookFillTitleVerdict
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


variable (tail : (k : X) → V k)
variable (report : (k : TitleKey) → TitleValue Id Party k)
variable (y : BookBankGap.Field → Int)
local notation "E" => extendIV p b cut d m (reportTail (bankTail y tail) report)

def joint34 (n : Nat) :=
  ∃ z v, let o := fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E))))
         ((((twelve p q terms xs b other c a B cut day amount o ∧
           fits (offsetItem q x comparison (actorKind Id Party (saleKind (successorValue Id Party
             (titleType Id Party (bankType V)))))) terms xs q.reading o) ∧ attribution q terms xs u f closed o) ∧
           fits (bondItem p hearing (successorValue Id Party (titleType Id Party (bankType V)))) terms xs q.reading o ∧
           fits (saleItem p B pool cash (successorValue Id Party (titleType Id Party (bankType V)))) terms xs q.reading o) ∧
         fitsIV p terms xs b d m cut q.reading o ∧ recordedIV o = ledgerIV p b d m cut) ∧
         (∀ k, fits (titleItem p d m onDay cut g acct (V := bankType V) k) terms xs q.reading o) ∧
         ∀ i, fits (bankItem bank gap V i) terms xs q.reading o

theorem joint34_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (allowed : BookSanctions.allowed q x) (n : Nat) :
    joint34 p q terms xs b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap tail report y n ↔
      (lo amount (summaryOf B cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf B cut day xs)) ∧
      (sameDocument p d m cut g ∧ report = titleLedger p d m onDay cut g acct) ∧
        BookBankGap.possible bank gap q.reading y := by
  have original := joint32_exact p q terms xs b other c a out cut day amount x comparison
    u f closed hearing pool cash onDay d m g acct (bankTail y tail) report ok run before after
    ord cap link fault same bondOK sale initial deal valid allowed n
  have read (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) :=
    bank_group_fit terms xs q.reading bank gap
      (fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E)))))
  constructor
  · rintro ⟨z,v,prior,title,extra⟩
    obtain ⟨bounds,doc⟩ := original.mp ⟨z,v,prior,title⟩
    exact ⟨bounds,doc,(read z v).mp extra⟩
  rintro ⟨bounds,doc,extra⟩
  obtain ⟨z,v,prior,title⟩ := original.mpr ⟨bounds,doc⟩
  exact ⟨z,v,prior,title,(read z v).mpr extra⟩

def bankOK := match gap with
  | none => true
  | some delta => BookBankGap.passes bank delta

theorem bankOK_exact (r : Profile) :
    bankOK bank gap = true ↔ ∃ y, BookBankGap.possible bank gap r y := by
  have eq : works (BookBankGap.refs bank) (BookBankGap.plan bank gap)
      (fun b => b = BookBankGap.input bank) r ↔ ∃ y, BookBankGap.possible bank gap r y := by
    rw [BookBankGap.works_exact]
    constructor
    · rintro ⟨sh,v,h⟩
      exact ⟨_,(BookBankGap.range_exact ..).mpr ⟨sh,v,h,rfl⟩⟩
    rintro ⟨y,h⟩
    obtain ⟨sh,v,fit,_⟩ := (BookBankGap.range_exact ..).mp h
    exact ⟨sh,v,fit⟩
  rw [← eq]
  cases gap with
  | none => exact iff_of_true rfl (BookBankGap.separate bank r)
  | some delta => exact BookBankGap.test_exact bank delta r

end Obligations.Audit.BookFill
