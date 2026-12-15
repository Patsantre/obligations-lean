import Audit.BookProceeds
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Events
variable (p : ConsecutivePayments Id P) (rows : List (Notice Id))
  (cut : Moment) (day limit : Nat)

variable (s : Summary Id P)
theorem realized (q : BookSanctions.Case Id P) (terms : Terms) (profile : q.reading = sarbash)
    (ok : calculate p rows cut day q.interest.cut.day = some s) :
    Realized p q terms s.base cut day s.amount (Summary.pool p s) (total s.lots)
      s.first.sold.day (Summary.split p s) := by
  have h := (calculate_exact ..).mp ok
  have head : s.first ∈ s.lots := .head _
  obtain ⟨_,_,_,_,_,_,time⟩ := (read_sound _ _ _ _ _ _ h.read).2 s.first head
  have clock : s.first.sold.day ≤ cut.day := Nat.le_of_not_gt (fun lt => by
    simp [Moment.before,lt] at time)
  refine ⟨h.valid,(h.stable _ head).1,clock,h.ended,rfl,(h.stable _ head).2,?_,h.aggregate⟩
  rw [profile]
  exact (conserved _ _ _).1

theorem reconstructed (j : Journal Id P) (ok : calculate p rows cut day limit = some s)
    (paymentIn : payment j (debtOf p) p.suretyPayment.day = some p)
    (row : Events.saleAt j (debtOf p) cut day = some (Summary.row p day s)) :
    reconstruct j (debtOf p) cut day = some (p,Summary.grouped p s) := by
  have h := (calculate_exact ..).mp ok
  unfold reconstruct
  rw [row]
  simp only [Summary.row,bind,Option.bind,paymentIn,h.post,Except.toOption]
  rfl

variable (d : Identity.Case Id P sarbash)
def expand (ok : calculate d.p rows d.cut d.day limit = some s)
    (grouped : d.out = Summary.grouped d.p s) (amount : d.amount = s.amount) : Batch d rows := by
  have h := (calculate_exact ..).mp ok
  refine ⟨s.base,s.lots,Summary.pool d.p s,s.first.sold.day,limit,h.post,h.read,rfl,
    fun x mem => (h.stable x mem).2,fun x mem => (h.stable x mem).1,grouped,?_⟩
  rw [amount]
  exact h.final

def summaryFor (dayLimit : Nat) :=
  (calculate p rows cut day dayLimit).map (Summary.row p day)

def journalFor (days : List Nat) : Journal Id P :=
  ⟨[p],days.filterMap fun k => summaryFor p rows cut k limit⟩

end Obligations.Audit.BookFill.Sales
