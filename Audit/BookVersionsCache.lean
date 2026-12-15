import Audit.BookVersionsFamily
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

variable [DecidableEq I] {X : Type}

@[noinline] def lookup (fallback : I → X) : List (I × X) → I → X
  | [], i => fallback i
  | (j,x)::tail,i => if i = j then x else lookup fallback tail i

@[noinline] def store (ids : List I) (f : I → X) : I → X :=
  lookup f (ids.map (fun i => (i,f i)))

theorem store_eq (ids : List I) (f : I → X) : store ids f = f := by
  funext i
  unfold store
  induction ids with
  | nil => rfl
  | cons j tail ih =>
    rw [List.map_cons,lookup]
    split
    · next eq => rw [eq]
    exact ih

variable (ids : List I) (ks : List (Cell I)) (rows : I → List (Line I))

def cached : Nat → I → List (Line I)
  | 0 => store ids rows
  | n+1 =>
    let current := cached n
    store ids (fun i => (current i).filter (retain ids ks current))

theorem cached_eq (n : Nat) : cached ids ks rows n = prune ids ks rows n := by
  induction n with
  | zero => exact store_eq ids rows
  | succ n ih => rw [cached,store_eq,ih,prune]

def fastScan := ids.all fun i => !(cached ids ks rows (bound rows ids) i).isEmpty

theorem fast_eq : fastScan ids ks rows = scan ids ks rows := by
  simp only [fastScan,BookPropagation.scan,cached_eq]

end Obligations.Audit.BookFill.Versions
