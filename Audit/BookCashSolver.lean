import Audit.BookCashSearch
import Audit.BookCashRange
import Audit.BookCashForeign

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

variable (j : Attempt String P) (early : Refusal)

def integrated :=
  solution g p a z days r ev qs ds c x e u choice m mode h y ∧ secondPosition g days j early ∧
  foreignLaw g p a r c y.totals u y.posting y.state

def solve := search g p a z days r ev qs ds c x e u (pick g days) m mode h


theorem solve_exact (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    solve g p a z days r ev qs ds c x e u m mode h = some y ↔
      ∃ n, integrated g p a z days r ev qs ds c x e u n m mode h y j early := by
  unfold solve
  rw [search_exact g p a z days r ev qs ds c x e u (pick g days) m mode h y ok,
    ← representative_solution g p a z days r ev qs ds c x e u m mode h y ok]
  constructor
  · rintro ⟨n,w⟩
    exact ⟨n,w,second_read g p a z days j early ok iso ready,
      foreign_all g p a z days r ev qs ds c x e _ u n _ _ _ m mode _ _ _ h w⟩
  · rintro ⟨n,w,_⟩
    exact ⟨n,w⟩

theorem solve_none (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    solve g p a z days r ev qs ds c x e u m mode h = none ↔
      ¬ ∃ t n, integrated g p a z days r ev qs ds c x e u n m mode h t j early := by
  constructor
  · rintro no ⟨t,n,w⟩
    have read := (solve_exact g p a z days r ev qs ds c x e u m mode h t j early ok iso ready).mpr ⟨n,w⟩
    rw [no] at read
    contradiction
  · intro no
    cases read : solve g p a z days r ev qs ds c x e u m mode h with
    | none => rfl
    | some t => exact False.elim (no ⟨t,(solve_exact g p a z days r ev qs ds c x e u m mode h t j early ok iso ready).mp read⟩)

theorem solve_all (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) (read : solve g p a z days r ev qs ds c x e u m mode h = some y) (t : Proposal P) :
    integrated g p a z days r ev qs ds c x e u choice m mode h t j early ↔
      t = y ∧ BookSanctions.allowed (docket g days) choice := by
  obtain ⟨n,w,second,foreign⟩ := (solve_exact g p a z days r ev qs ds c x e u m mode h y j early ok iso ready).mp read
  have spec := solution_range g p a z days r ev qs ds c x e u n m mode h y ok w choice
  constructor
  · intro law
    have alt := (solve_exact g p a z days r ev qs ds c x e u m mode h t j early ok iso ready).mpr ⟨choice,law⟩
    have eq := Option.some.inj (alt.symm.trans read)
    subst t
    exact ⟨rfl,spec.mp law.1⟩
  · rintro ⟨rfl,allowed⟩
    exact ⟨spec.mpr allowed,second,foreign⟩

end Obligations.Audit.BookCash
