import Audit.BookFillVerdict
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

theorem record_exact :
    (read o = record p a b other n ∧ Witness partialOffer (offer p b c) (o (.inr none))) ↔
      ∃ tail : (k : X) → V k, o = fullRecord p b other c a n tail := by
  constructor
  · rintro ⟨eq,w⟩
    refine ⟨fun k => o (.inr (some k)),?_⟩
    funext k
    rcases k with k|(_|_)
    · exact congrFun eq k
    · exact (right p b c _).mp w
    · rfl
  rintro ⟨tail,rfl⟩
  exact ⟨rfl,(right p b c _).mpr rfl⟩

theorem full_check (ord : b ≤ a) (ok : matchesLast p out b) :
    (∀ u, histories cut day u → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) r u js ks) ↔
    ∀ files : Lawsuits Id Party,
      allReady terms files r s ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
        ∃ tail : (k : X) → V k, allFit terms files r s (fullRecord p b other c a n tail) := by
  rw [seven_all _ _ _ _ _ _ _ _ _ _ _ _ ord,and_iff_right ok]
  apply forall_congr'
  intro files
  apply and_congr_right
  intro _
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,e,w,h⟩
    obtain ⟨tail,rfl⟩ := (record_exact p b other c z a m).mp ⟨e,w⟩
    exact ⟨tail,h⟩
  rintro ⟨tail,h⟩
  exact ⟨fullRecord p b other c a m tail,rfl,(right p b c _).mpr rfl,h⟩

def unfilled (q : Paragraph) :=
  match q with
  | ⟨.notion,⟨1,_⟩⟩ | ⟨.performance,⟨7,_⟩⟩ => false
  | _ => (selectTag q).isNone

theorem count :
    (ParagraphReview.paragraphs.filter fun q => unfilled (leader q)).length = 98 ∧
    (roots.filter unfilled).length = 76 := ⟨rfl,rfl⟩

theorem exact_count (q : Paragraph) : unfilled q = true ↔ remaining q := by
  unfold unfilled remaining exceptFor missing
  split
  · exact iff_of_false (by decide) (fun h => h.1.2 rfl)
  · exact iff_of_false (by decide) (fun h => h.2 rfl)
  rename_i h g
  rw [Option.isNone_iff_eq_none]
  exact ⟨fun e => ⟨⟨e,fun eq => by subst q; exact h (by decide) rfl⟩,
    fun eq => by subst q; exact g (by decide) rfl⟩,fun h => h.1.1⟩

end Obligations.Audit.BookFill
