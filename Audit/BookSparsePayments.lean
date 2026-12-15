import Audit.BookSparseArchive
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

structure Episode (T : Type) where
  s : Stages
  tag : Field → T
  payment : repeatModel.admissible s.payment
  suit : filingModel.admissible s.filing

variable (e : Episode T)
abbrev Values := fun _ : Field => Option Nat

def fragment : Fragment Field Values T sarbash where
  I := Bool
  C := Unit
  E := Unit
  H := Unit
  refs := refs e.s
  plan := plan e.s
  scope := fun b => b = BookChronology.input e.s
  localOK := by
    rintro b rfl
    exact valid e.s _ e.payment e.suit
  tag := fun _ => e.tag

def before : Question := question (fragment e) (BookChronology.input e.s) (index (refs e.s) false)
def total := BookChronology.split e.s

theorem before_answer {g : Question → Reply} (h : sound g) :
    g (before e) = put (before e) (total e) := by
  obtain ⟨x,w,a⟩ := h (before e) e.payment
  have eq : x = total e := (repeat_iff _ e.payment x).mp w.1
  cases eq
  exact a

theorem witness_range (n : Nat) :
    Witness filingModel e.s.filing n ↔ minimum e.s.filing ≤ n ∧ n ≤ maximum e.s.filing := by
  refine ⟨fun h => h.1,fun v => ?_⟩
  have w := award_ok (fun _ => n) _ e.suit
  rwa [award,Nat.max_eq_right v.1,Nat.min_eq_right v.2] at w

theorem fit (g : Question → Reply) (h : sound g) (o : Ledger Values T) :
    explains (fragment e) (BookChronology.input e.s) o g ↔
      ∃ n, g (issue e.s.filing) = decisionOf n ∧
        e.s.last = some (total e).creditedFromSurety ∧ atTag o e.tag = BookChronology.sheet (total e) n := by
  rw [explain_exact _ _ _ _ (show (fragment e).scope (BookChronology.input e.s) from rfl)]
  constructor
  · intro rows
    obtain ⟨x,w,_,left⟩ := rows false rfl
    obtain ⟨n,_,hit,right⟩ := rows true rfl
    change PaymentSplit at x
    change Nat at n
    have eq : x = total e := (repeat_iff _ e.payment x).mp w.1
    subst x
    have l := (stamped ..).mp left
    have r := (stamped ..).mp right
    have credit : atTag o e.tag .credit = some (total e).creditedFromSurety := l .credit _ rfl
    have last : atTag o e.tag .credit = e.s.last := r .credit _ rfl
    refine ⟨n,hit,last.symm.trans credit,?_⟩
    funext k
    cases k
    · exact credit
    · exact l .excess _ rfl
    · exact l .repeated _ rfl
    exact r .surviving _ rfl
  rintro ⟨n,hit,last,eq⟩ i _
  cases i
  · obtain ⟨x,w⟩ := repeat_realizable _ e.payment
    have same : x = total e := (repeat_iff _ e.payment x).mp w.1
    subst x
    refine ⟨total e,w,before_answer _ h,(stamped e.tag (earlier (total e)) o).mpr ?_⟩
    rw [eq]
    rintro (_|_|_|_) v t <;> first | exact Option.some.inj t | cases t
  refine ⟨n,(witness_range _ _).mpr (required e.suit h hit),hit,(stamped e.tag (later e.s n) o).mpr ?_⟩
  rw [eq]
  rintro (_|_|_|_) v t
  · exact last.symm.trans (Option.some.inj t)
  all_goals first | exact Option.some.inj t | cases t
end Payments
end Obligations.Audit.BookFill.Sparse
