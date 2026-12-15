import Audit.BookOrderCompactGlobal
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]

structure Entry (J : Type) where
  file : J
  debt : DebtId
  time : Surety.Moment
  part : Subsidiary.Portion

structure Sum (J : Type) where
  constant : Nat
  terms : List (Entry J)

def value (f : J → Amounts) (s : Sum J) :=
  s.constant + (s.terms.map fun (x : Entry J) => f x.file x.debt x.time x.part).foldl (· + ·) 0

structure Equation (J : Type) where
  lhs : Sum J
  rhs : Sum J

def depends (q : Equation J) := q.lhs.terms.map Entry.file ++ q.rhs.terms.map Entry.file
def check (q : Equation J) (f : J → Amounts) := decide (value f q.lhs = value f q.rhs)

theorem sum_local (s : Sum J) (f g : J → Amounts)
    (same : agreesOn (s.terms.map Entry.file) f g) : value f s = value g s := by
  have eq (ls : List (Entry J)) (h : agreesOn (ls.map Entry.file) f g) :
      ls.map (fun x => f x.file x.debt x.time x.part) =
      ls.map (fun x => g x.file x.debt x.time x.part) := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,h x.file (.head _),ih (fun _ m => h _ (.tail _ m))]
  rw [value,value,eq _ same]

theorem check_local : supported (fun q f => check q f = true) (@depends J) := by
  intro q f g h
  have l := sum_local q.lhs f g (fun i m => h i (List.mem_append_of_mem_left _ m))
  have r := sum_local q.rhs f g (fun i m => h i (List.mem_append_of_mem_right _ m))
  simp only [check,l,r]
  exact id

variable [DecidableEq J] (files : J → Dossier P B)
theorem equations105 (requirements : Q → Equation J) :
    unified files (fun i f => value f (requirements i).lhs = value f (requirements i).rhs) ↔
      ∀ ids qs, inspect files (depends ∘ requirements) (fun i => check (requirements i)) ids qs = true := by
  have h := all105 files (depends ∘ requirements) (fun i => check (requirements i))
    (fun i => check_local (requirements i))
  simpa only [check,decide_eq_true_eq] using h

end Obligations.Audit.FiniteConsistency
