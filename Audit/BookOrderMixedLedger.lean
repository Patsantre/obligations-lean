import Audit.BookOrderMixedBalance
import Audit.BookOrderMixedOutcomes
import Audit.BookOrderMixedSparse
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace Chain
variable (xs : List Entry) (s : State) (accept : State → Bool)
def review : Constraint where
  reads := pairs xs
  run := fun r => clean xs && match book s (sort r xs) with
    | .error _ => false
    | .ok t => accept t
  stable := by
    intro f g h
    have eq := sort_local f g xs (fun x m y n => h _ ((Composition.member_bind ..).mpr
      ⟨x,m,List.mem_map_of_mem (fun z => (key x,key z)) n⟩))
    simp only [eq]

def reflects (r : Relation) :=
  clean xs = true ∧ ∃ ys t, (∀ x, x ∈ xs ↔ x ∈ ys) ∧ ordered r ys ∧
    book s ys = .ok t ∧ accept t = true ∧ Conserved s t (sum cashIn ys) (sum bound ys)

theorem review_exact {r : Relation} (ok : chronological r) :
    (review xs s accept).run r = true ↔ reflects xs s accept r := by
  simp only [review,Bool.and_eq_true,reflects]
  apply and_congr_right
  intro good
  constructor
  · intro test
    cases run : book s (sort r xs) with
    | error err => simp [run] at test
    | ok t =>
      exact ⟨sort r xs,t,fun x => (member_sort ..).symm,sorted r ok xs good,run,
        by simpa [run] using test,conserved _ _ _ run⟩
  rintro ⟨ys,t,m,ord,h,yes,_⟩
  have eq := unique r ok _ ys (sorted r ok xs good) ord (fun x => (member_sort ..).trans (m x))
  simp [eq,h,yes]

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
def withBook : Option J → Constraint
  | none => sparse (review xs s accept)
  | some j => rules j

theorem ledger105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    audit a.journal rows vs edge (withBook xs s accept rules) ids (none :: js.map some) = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ reflects xs s accept r := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,ok,c,all,w⟩
    exact ⟨r,⟨ok,c,fun j => all (some j),w⟩,(review_exact xs s accept c).mp ((sparse_exact _ c).symm.trans (all none))⟩
  rintro ⟨r,⟨ok,c,all,w⟩,booked⟩
  refine ⟨r,ok,c,?_,w⟩
  rintro (_|j)
  · exact (sparse_exact _ c).trans ((review_exact xs s accept c).mpr booked)
  exact all j
end Chain

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
