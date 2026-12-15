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

def attemptedNotice (id : String) (cap : Nat) (expired : Bool) : Setoff.Notice P :=
  let released := contractId p
  let money := Setoff.Subject.money g.wires.ruble
  {id,declarant := u.incoming,recipient := c.buyer,delivery := .received u.cut.day,
   orderInDay := u.cut.withinDay,limit := some cap,
   active := ⟨⟨u.counter,u.counter,c.buyer,s.buyer⟩,money,.dated [⟨u.cut,u.amount⟩],
    .whole,.ordinary,.decided expired u.cut⟩,
   passive := {target := ⟨released,released,u.incoming,c.buyer⟩,subject := money,
               term := .dated [⟨u.cut,b.account.remaining⟩]}}

def crossBook : Discharge.Book String P :=
  let line := fun (target : Discharge.Target String P) (amount : Nat) =>
    let ref := Damages.Ref.mk target.contract target.duty "остаток" target.debtor target.creditor u.cut
    let schedule : Delay.Schedule String P := ⟨ref,u.cut,amount,[⟨u.cut,amount⟩],[],u.known⟩
    Discharge.Duty.mk {schedule} true
  let n := attemptedNotice g p c u o b "" 0 false
  {duties := [line n.active.target u.amount,line n.passive.target b.account.remaining]}

def foreignLaw :=
  ∀ id cap expired,
    let notice := attemptedNotice g p c u o b id cap expired
    let book := crossBook g p c u o b
    ∃ res, Setoff.evaluate book [notice] u.known = .ok res ∧
      Witness (SetoffPostingConsistency.model P) ⟨(book,[notice]),u.cut,u.known,()⟩ res ∧
      res.entries = [] ∧ res.applied id = 0 ∧
      (expired = true → Witness (SetoffAmountConsistency.barredModel P)
        ⟨(book,notice),u.cut,u.known,()⟩ res.entries) ∧
      (file g p a r c (afterOffset out o) u).setoff u.incoming
        (counter (s := s) c u) cap true u.cut u.known =
          .ok ⟨.belongsToAnother,b.account.remaining,u.amount⟩

theorem foreign_exact
    (prior : withOffset g p a z days r ev qs ds c x e out u choice breach effect risk m mode o b v h)
    (t : Moment) (start : v.effective = some t) : foreignLaw g p a r c out u o b := by
  obtain ⟨_,_,_,good,_,_,_,_,_,obj,_⟩ := prior
  obtain ⟨_,_,_,refusal⟩ := obj t start
  intro id cap expired
  let notice := attemptedNotice g p c u o b id cap expired
  let book := crossBook g p c u o b
  obtain ⟨res,read,empty,w⟩ := AssumedForeignSetoff.foreign_posting book notice u.cut u.known good.2.2.2.2.1
  refine ⟨res,read,w,empty,by simp [Setoff.Result.applied,empty],?_,(refusal cap true).2⟩
  intro bar
  have known := good.2.2.1
  have old : notice.active.limitationExpired.atTime u.known = some true := by
    change (ClaimTransfer.Statutory.Evidence.decided expired u.cut).atTime u.known = some true
    simp [ClaimTransfer.Statutory.Evidence.atTime,known,bar]
  obtain ⟨entries,proof⟩ := SetoffAmountConsistency.barred_realizable
    (⟨(book,notice),u.cut,u.known,()⟩ : Assessment _ Unit) old
  have no : entries = [] := proof.1
  rw [empty,← no]
  exact proof

theorem foreign_all
    (prior : withOffset g p a z days r ev qs ds c x e out u choice breach effect risk m mode o b v h) :
    foreignLaw g p a r c out u o b := by
  have decision := prior.2.2.2.2.2.2.2.1
  have modeEq : v.mode = .replacement := prior.2.2.2.2.2.1
  have owes : v.mode.owesIncoming = true := by rw [modeEq]; rfl
  obtain ⟨t,start,_⟩ := decision.1.2.2.2.mp (decision.1.2.1.mp owes)
  exact foreign_exact g p a z days r ev qs ds c x e out u choice breach effect risk m mode o b v h
    prior t start

end Obligations.Audit.BookCash
