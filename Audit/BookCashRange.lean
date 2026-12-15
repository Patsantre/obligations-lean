import Audit.BookCashCandidate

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

open CourtAwardRange

/-- Выбор свидетеля существования. При интервале берётся нижний конец,
при открытом минимуме нет определённого числа. -/
def representative : Awards → Option Nat
  | .openMinimum => none
  | .interval first _ => some first

def pick := ((BookSanctions.domain (docket g days)).toOption.bind representative)

theorem pick_allowed (ok : inputs g p a z days)
    (existsChoice : BookSanctions.allowed (docket g days) choice) :
    BookSanctions.allowed (docket g days) (pick g days) := by
  have cond : conditions g days := ok.2.2.2.2.2.2.2.2
  obtain ⟨bounds,read,range⟩ := BookSanctions.domain_exact (docket g days) cond.2.2.2.1
  rw [range] at existsChoice ⊢
  unfold pick
  rw [read]
  cases bounds <;> cases choice <;>
    simp [Awards.admits,Except.toOption,Option.bind,representative] at existsChoice ⊢
  exact Nat.le_trans existsChoice.1 existsChoice.2

theorem solution_range (ok : inputs g p a z days)
    (yes : solution g p a z days r ev qs ds c x e u choice m mode h y) (other : Option Nat) :
    solution g p a z days r ev qs ds c x e u other m mode h y ↔
      BookSanctions.allowed (docket g days) other := by
  obtain ⟨⟨sc,fixedR,sale,tail⟩,rest⟩ := yes
  have spec := transfer_exact g p a z days r ev qs ds c ok fixedR sc
  obtain ⟨tested,same⟩ := (spec _ _ _).mp sale
  have pass := check_exact g p a z days r ev qs ds ok
  obtain ⟨follow,cover,current⟩ := (pass _).mp tested
  have exactJoin := joined_iff g p a z days r ev qs ds ok follow cover
  constructor
  · intro alt
    have result := (pass other).mp ((spec _ _ _).mp alt.1.2.2.1).1
    exact ((exactJoin other).mp result.2.2).1
  · intro accepted
    have updated := (exactJoin other).mpr ⟨accepted,((exactJoin choice).mp current).2⟩
    exact ⟨⟨sc,fixedR,(spec _ _ _).mpr ⟨(pass other).mpr ⟨follow,cover,updated⟩,same⟩,tail⟩,rest⟩

theorem representative_solution (ok : inputs g p a z days) :
    (∃ n, solution g p a z days r ev qs ds c x e u n m mode h y) ↔
      solution g p a z days r ev qs ds c x e u (pick g days) m mode h y := by
  constructor
  · rintro ⟨n,yes⟩
    have spec := solution_range g p a z days r ev qs ds c x e u n m mode h y ok yes
    exact (spec _).mpr (pick_allowed g p a z days n ok ((spec n).mp yes))
  · exact fun yes => ⟨_,yes⟩

end Obligations.Audit.BookCash
