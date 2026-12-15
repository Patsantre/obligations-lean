import Audit.BookFillChargesWindow
import Audit.BookFillChargesTests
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
variable (s : Supply Id Party (fields Id Party V) afterCharges)
local notation "D" => rest terms (plus p b other c (withCharges p q s))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

theorem twelve_program (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (sequence : p.suretyPayment.day ≤ cut.day) (ended : cut.day ≤ day)
    (balance : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (tail : (k : X) → V k) :
    let possible := fun n x => ∃ v, twelve p q terms xs b other c a out cut day amount
      (fullRecord p b other c a n (extras q x v tail))
    (∃ n x, possible n x) ∧
    (∀ n x, possible n x ↔
      (lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)) ∧
      BookSanctions.allowed q x) ∧
    ((∃ issue, BookChronology.claims p out cut day xs = .error issue) ↔
      ∃ n m x, possible n x ∧ possible m x ∧ n ≠ m) := by
  intro poss
  have good := last p out a b run before after
  have compatible := linked p q b a out run before after cap link
  have exactResult (n x) := (all_choices p q terms xs b other c a out cut day amount ok ord good tail n x).trans
    (and_iff_right compatible)
  let t := summaryOf out cut day xs
  have limits := endpoints cut day amount t (summary_ok out cut day xs).2
  obtain ⟨x,yes⟩ := BookSanctions.exists_choice q ok
  have lower := (exactResult _ x).mpr ⟨(range ..).mp limits.1,yes⟩
  have upper := (exactResult _ x).mpr ⟨(range ..).mp limits.2,yes⟩
  refine ⟨⟨_,x,lower⟩,exactResult,?_⟩
  have gaps := ((BookChronology.program p out a b cut day amount q.reading run before after ord
    sequence ended balance).2 xs).2.2.2
  rw [gaps,docket,uncertain]
  constructor
  · intro h
    exact ⟨_,_,x,lower,upper,Nat.ne_of_lt h⟩
  rintro ⟨n,m,y,firstOK,secondOK,ne⟩
  have h := ((exactResult n y).mp firstOK).1
  have g := ((exactResult m y).mp secondOK).1
  omega

theorem twelve_test (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (same : aligned p q b) (tail : (k : X) → V k)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option X))) :
    passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day xs,chosen ++ more,keys⟩ := by
  let t := summaryOf out cut day xs
  obtain ⟨x,w⟩ := BookSanctions.exists_choice q ok
  have bounds := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok out cut day xs).2).1
  obtain ⟨v,h⟩ := (all_choices p q terms xs b other c a out cut day amount ok ord lastOK tail
    (lo amount t) x).mpr ⟨same,bounds,w⟩
  have rows := twelve_rows p q terms xs b other c a out cut day amount s ok ord lastOK _ h
  exact BookColumns.subset R W _ _ _ _ (fun i m => (rows i m).1) (fun i m => (rows i m).2) keys

end Obligations.Audit.BookFill
