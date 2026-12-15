import Audit.BookBatchSlots
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "A" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 1500000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)

theorem shared_sheet (ord : b ≤ a) (fixed : staticRows s) (good : G) :
    ∃ o : Full V, common R F ((A) []) o ∧
      ∀ xs n, (B) xs n → common R F ((A) xs) (setSurviving o n) := by
  rw [BookColumns.compatible] at good
  obtain ⟨_,o,accept⟩ := good (stamp cut day []) rfl
  refine ⟨o,(BookColumns.joint ..).mpr accept,?_⟩
  obtain ⟨core,extra⟩ := (whole_exact p out a b other cut day amount D [] r o).mp accept
  obtain ⟨matched,m,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
  have fit := (fits_iff p out a b other cut day amount terms [] r s o).mp extra
  intro xs n bounds
  apply (BookColumns.joint R W (stamp cut day xs) r _).mpr
  apply (whole_exact p out a b other cut day amount D xs r _).mpr
  refine ⟨(exact_result _ _ _ _ _ _ _ _ _ _ ord _).mpr ⟨matched,n,(range ..).mpr bounds,?_⟩,
    (fits_iff p out a b other cut day amount terms xs r s _).mpr (static_move fixed terms [] xs r o n fit)⟩
  funext k
  cases k <;> first | rfl | exact congrFun eq _

theorem sheet_bounds (ord : b ≤ a) (xs : Lawsuits Id Party) (o : Full V)
    (h : common R F ((A) xs) o) :
    ∃ n, o (.inl .surviving) = some n ∧ (B) xs n := by
  have ok := (BookColumns.joint R W (stamp cut day xs) r o).mp h
  have core := ((whole_exact p out a b other cut day amount D xs r o).mp ok).1
  obtain ⟨_,n,w,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp core
  exact ⟨n,congrFun eq .surviving,(range ..).mp w⟩

end Obligations.Audit.BookFill
