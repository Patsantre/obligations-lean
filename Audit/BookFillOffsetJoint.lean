import Audit.BookFillOffsetScope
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

variable (tail : (k : X) → V k) (n : Nat)

def thirteen (z : BookSanctions.Result) :=
  ∃ v, let o := fullRecord p b other c a n (extras q x v (output z tail))
       twelve p q terms xs b other c a out cut day amount o ∧
       fits (offsetItem q x comparison V) terms xs q.reading o

local notation "J" => thirteen p q terms xs b other c a out cut day amount x comparison tail n

theorem thirteen_exact (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (z : BookSanctions.Result) :
    J z ↔ aligned p q b ∧
      (lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)) ∧
      accepted q x z := by
  have data := all_choices p q terms xs b other c a out cut day amount ok ord lastOK (output z tail) n x
  let recAt := fun v => fullRecord p b other c a n (extras q x v (output z tail))
  constructor
  · rintro ⟨v,h,line⟩
    obtain ⟨base,bounds,w⟩ := data.mp ⟨v,h⟩
    exact ⟨base,bounds,((exact_offset q terms xs x comparison (recAt v) ok).mp ⟨w,line⟩).2⟩
  rintro ⟨base,bounds,w⟩
  obtain ⟨v,h⟩ := data.mpr ⟨base,bounds,(BookSanctions.extend q ok x).mp ⟨z,w⟩⟩
  exact ⟨v,h,((exact_offset q terms xs x comparison (recAt v) ok).mpr ⟨rfl,w⟩).2⟩

theorem projection (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b) :
    (∃ z, J z) ↔ ∃ v, twelve p q terms xs b other c a out cut day amount
      (fullRecord p b other c a n (extras q x v tail)) := by
  rw [all_choices _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK]
  simp only [thirteen_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK,accepted,
    exists_and_left,BookSanctions.extend q ok x]

theorem totals (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    {z} (h : J z) {v} (w : Witness (DefaultInterestConsistency.model Id Party) q.interest v) :
    BookSanctions.reconciled q v z := by
  have e := (thirteen_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK z).mp h
  exact BookSanctions.agree q v z w.1 e.2.2.1

end Obligations.Audit.BookFill
