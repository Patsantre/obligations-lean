import Audit.BookFillRows
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (xs : Lawsuits Id Party) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

theorem canonical (q : Paragraph) (h : q ∈ roots) : leader q = q := by
  have e := (List.mem_filter.mp h).2
  unfold leader
  have eq := Option.isNone_iff_eq_none.mp e
  rw [eq]
  rfl

theorem onRoots (P : ∀ q, missing q → Prop) :
    (∀ q (h : missing q), P (leader q) (alias q h)) ↔ ∀ q (h : missing q), q ∈ roots → P q h := by
  constructor
  · intro test q h root
    have e := test q h
    have transport (k : Paragraph) (eq : k = q) (g : missing k) (v : P k g) : P q h := by subst k; exact v
    exact transport _ (canonical q root) _ e
  exact fun test q h => test _ _ (leader_root q)

theorem ready_iff :
    extraValid p out a b other cut day amount D xs r ↔ allReady terms xs r s := by
  apply Iff.trans _ (onRoots (fun q h => ready (s q h) terms xs r))
  exact forall_congr' fun q => forall_congr' fun h =>
    valid_row p out a b other cut day amount terms xs r s q h

theorem fits_iff (o : Full V) :
    extraFit p out a b other cut day amount D xs r o ↔ allFit terms xs r s o := by
  apply Iff.trans _ (onRoots (fun q h => fits (s q h) terms xs r o))
  exact forall_congr' fun q => forall_congr' fun h =>
    fit_row p out a b other cut day amount terms xs r s o q h

end Obligations.Audit.BookFill
