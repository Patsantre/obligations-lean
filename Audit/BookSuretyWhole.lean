import Audit.BookSuretySubset
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
variable {X : Type} {V : X → Type}
variable (d : Rest Id Party V)
local notation "A" => addr p cut day
local notation "T" => table p out a b other cut day amount
local notation "W" => whole p out a b other cut day amount d
local notation "R" => refsAt (location p cut day d)
variable (xs : Lawsuits Id Party) (r : Profile)
open ParagraphFields (extendsReport Outcome)

def extraValid :=
  ∀ q, selectTag q = none →
    LocalVariants.validUse (row R (BookColumns.book R W) (q,())) (assess (stamp cut day xs) r)

def extraFit (o : Full V) :=
  ∀ q, selectTag q = none → BookColumns.accepts R W (stamp cut day xs) r o (q,())

theorem valid_whole (ord : b ≤ a) :
    validAt R (BookColumns.plan R W) (stamp cut day xs) r ↔
      extraValid p out a b other cut day amount d xs r := by
  constructor
  · exact fun h q _ => h (q,())
  rintro h ⟨q,⟨⟩⟩
  cases e : selectTag q with
  | none => exact h q e
  | some i =>
    rw [← selected q i e]
    exact valid_included p out a b other cut day amount d xs r ord i

theorem whole_exact (o : Full V) :
    (∀ i, BookColumns.accepts R W (stamp cut day xs) r o i) ↔
      possible p out a b other cut day amount xs r (read o) ∧
        extraFit p out a b other cut day amount d xs r o := by
  unfold possible registry
  rw [RegistryIdentity.exact,BookColumns.joint]
  constructor
  · intro h
    exact ⟨fun i => (included p out a b other cut day amount d xs r o i).mp (h _),
      fun q _ => h (q,())⟩
  rintro ⟨core,more⟩ ⟨q,⟨⟩⟩
  cases e : selectTag q with
  | none => exact more q e
  | some i =>
    rw [← selected q i e]
    exact (included p out a b other cut day amount d xs r o i).mpr (core i)

def together (n : Nat) :=
  ∃ o : Full V, read o = record p a b other n ∧ extraFit p out a b other cut day amount d xs r o

theorem all105 (ord : b ≤ a) :
    (∀ u, histories cut day u → ∀ js ks,
      completeTest (location p cut day d) (BookColumns.plan R W) r u js ks) ↔
    matchesLast p out b ∧ ∀ files : Lawsuits Id Party,
      extraValid p out a b other cut day amount d files r ∧
      ∃ n, (lo amount (summaryOf out cut day files) ≤ n ∧ n ≤ hi amount (summaryOf out cut day files)) ∧
        together p out a b other cut day amount d files r n := by
  rw [← all_paragraphs,BookColumns.compatible]
  constructor
  · intro h
    have one (files : Lawsuits Id Party) :=
      h (stamp cut day files) rfl
    have matched : matchesLast p out b := by
      obtain ⟨o,w⟩ := (one []).2
      exact ((exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp
        ((whole_exact p out a b other cut day amount d [] r o).mp w).1).1
    refine ⟨matched,fun files => ?_⟩
    obtain ⟨good,o,w⟩ := one files
    obtain ⟨pay,more⟩ := (whole_exact p out a b other cut day amount d files r o).mp w
    obtain ⟨_,n,wn,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mp pay
    exact ⟨(valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mp good,n,(range ..).mp wn,o,eq,more⟩
  rintro ⟨matched,all⟩ u h
  rw [show u = stamp cut day u.history from h]
  obtain ⟨good,n,bounds,o,eq,more⟩ := all u.history
  refine ⟨(valid_whole _ _ _ _ _ _ _ _ _ _ _ ord).mpr good,o,
    (whole_exact p out a b other cut day amount d u.history r o).mpr ⟨?_,more⟩⟩
  exact (exact_result _ _ _ _ _ _ _ _ _ _ ord _).mpr ⟨matched,n,(range ..).mpr bounds,eq⟩

end Obligations.Audit.BookSuretyPayment
