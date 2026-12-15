import Audit.BookFillRemaining
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
open PaymentAllocation
open PartialPerformanceConsistency (partialOffer Outcome)
open DatedPaymentConsistency (datedPayment)
variable (p : ConsecutivePayments Id Party) (b other : Nat) (c : BookPayments.Contract)
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
  (o : Full (kind V)) (a n : Nat)
variable [DecidableEq Id] [DecidableEq Party] (out : PostedPayments Id Party)
  (cut : Moment) (day amount : Nat) (s : Supply Id Party (kind V) remaining)
local notation "D" => rest terms (plus p b other c s)
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

def check :=
  BookSuretyPayment.possible p out a b other cut day amount xs r (read o) ∧
  fits (refusal p b c V) terms xs r o ∧ fits (timing p b other c V) terms xs r o

theorem check_exact (ord : b ≤ a) :
    check p b other c terms xs r o a out cut day amount ↔
      matchesLast p out b ∧
      ∃ m, (lo amount (summaryOf out cut day xs) ≤ m ∧ m ≤ hi amount (summaryOf out cut day xs)) ∧
      ∃ tail : (k : X) → V k, o = fullRecord p b other c a m tail := by
  unfold check
  rw [exact_result _ _ _ _ _ _ _ _ _ _ ord,refusal_iff]
  constructor
  · rintro ⟨⟨ok,m,w,e⟩,⟨_,v⟩,_⟩
    exact ⟨ok,m,(range ..).mp w,(record_exact p b other c o a m).mp ⟨e,v⟩⟩
  rintro ⟨ok,m,bounds,tail,rfl⟩
  refine ⟨⟨ok,m,(range ..).mpr bounds,rfl⟩,⟨rfl,(right p b c _).mpr rfl⟩,?_⟩
  exact timing_fits p b other c terms xs r _ a m rfl

theorem combined (ord : b ≤ a) (ok : matchesLast p out b)
    (tail : (k : X) → V k) :
    check p b other c terms xs r (fullRecord p b other c a n tail) a out cut day amount ↔
      lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs) := by
  rw [check_exact _ _ _ _ _ _ _ _ _ _ _ _ _ ord]
  constructor
  · rintro ⟨_,m,h,_,e⟩
    have eq : n = m := Option.some.inj (congrFun e (.inl .surviving))
    exact eq.symm ▸ h
  exact fun h => ⟨ok,n,h,tail,rfl⟩

theorem every_list (ord : b ≤ a) (ok : matchesLast p out b)
    (tail : (k : X) → V k) :
    ∃ n, check p b other c terms xs r (fullRecord p b other c a n tail) a out cut day amount := by
  let t := summaryOf out cut day xs
  have good := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok out cut day xs).2).1
  exact ⟨lo amount t,(combined _ _ _ _ _ _ _ _ _ _ _ _ _ ord ok tail).mpr good⟩

end Obligations.Audit.BookFill
