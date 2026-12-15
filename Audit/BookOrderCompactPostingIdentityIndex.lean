import Audit.BookOrderCompactPostingCross
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck

abbrev Target (P : Type) := Discharge.Target String P
structure Card (P : Type) where
  target : Target P
  face : Nat
  deriving DecidableEq

def code (t : Target P) : DebtId := (t.contract,t.duty)
def lookup (cs : List (Card P)) (d : DebtId) :=
  cs.find? fun c => decide (code c.target = d)

def faithful (cs : List (Card P)) (ts : List (Target P)) (ds : List DebtId)
    (f : DebtId → Option (Card P)) :=
  (∀ c ∈ cs, f (code c.target) = some c) ∧
  (∀ t ∈ ts, ∃ c, f (code t) = some c ∧ c.target = t) ∧
  (∀ d ∈ ds, (f d).isSome = true) ∧
  ∀ d c, f d = some c → c ∈ cs ∧ code c.target = d

def checkIndex (cs : List (Card P)) (ts : List (Target P)) (ds : List DebtId) :=
  cs.all (fun c => decide (lookup cs (code c.target) = some c)) &&
  ts.all (fun t => decide ((lookup cs (code t)).map Card.target = some t)) &&
  ds.all (fun d => (lookup cs d).isSome)

theorem found (cs : List (Card P)) (d : DebtId) (c : Card P) (h : lookup cs d = some c) :
    c ∈ cs ∧ code c.target = d := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : code x.target = d
    · simp [lookup,List.find?,e] at h
      exact h ▸ ⟨List.Mem.head _,e⟩
    simp [lookup,List.find?,e] at h
    exact ⟨.tail _ (ih h).1,(ih h).2⟩

theorem present (cs : List (Card P)) (x : Card P) (m : x ∈ cs) :
    ∃ c, lookup cs (code x.target) = some c := by
  induction cs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : code y.target = code x.target
    · exact ⟨y,by simp [lookup,List.find?,e]⟩
    rcases List.mem_cons.mp m with rfl|u
    · contradiction
    obtain ⟨c,h⟩ := ih u
    exact ⟨c,by simpa [lookup,List.find?,e] using h⟩

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
