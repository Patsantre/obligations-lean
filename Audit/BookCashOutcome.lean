import Audit.BookCashOffsetJoint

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

/-- При фиксированной трактовке единственна вся цепочка, включая отказ
рассчитать предел взыскания при неполных сведениях о наследстве. -/
theorem outcome_unique (ok : inputs g p a z days)
    (out' : Totals) (o' : AssignedSetoff.Result P)
    (b' : Running String P o'.holderRemaining) (v' : Decision)
    (left : withOffset g p a z days r ev qs ds c x e out u choice breach effect risk m mode o b v h)
    (right : withOffset g p a z days r ev qs ds c x e out' u choice breach effect risk m mode o' b' v' h) :
    out = out' ∧ o = o' ∧ HEq b b' ∧ v = v' ∧
    estateBalance g p a r c (afterOffset out o) u b h =
      estateBalance g p a r c (afterOffset out' o') u b' h := by
  have same := balances_unique g p a days r c x e out out'
    left.1.2.2.2.2.1 right.1.2.2.2.2.1
  subst out'
  obtain ⟨_,_,post,_,run,_,_⟩ := (withOffset_exact g p a z days r ev qs ds c x e out u
    choice breach effect risk m mode o b v h ok).mp left
  obtain ⟨_,_,post',_,run',_,_⟩ := (withOffset_exact g p a z days r ev qs ds c x e out u
    choice breach effect risk m mode o' b' v' h ok).mp right
  have equal := Option.some.inj (Except.ok.inj (post.symm.trans post'))
  subst o'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (run.symm.trans run'))
  exact ⟨rfl,rfl,HEq.rfl,rfl,rfl⟩

end Obligations.Audit.BookCash
