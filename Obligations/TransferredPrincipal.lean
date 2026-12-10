import Obligations.Setoff
import Obligations.SuccessiveNotice

/-! Денежное требование с единым сроком. Одна выписка об уступках и
платежах задаёт доли и прекращения в общей книге обязательств. -/
namespace Obligations.ClaimTransfer
open Surety (Moment)
variable {Party : Type}

structure Principal (Party : Type) where
  chain : Series String Party Setoff.Subject
  contract : String
  dueDay : Nat

def Principal.price (c : Principal Party) : Setoff.Claim Party :=
  let right := c.chain.base.claim
  {target := ⟨c.contract,right.id,right.debtor,right.creditor⟩,subject := right.item,
   term := .dated [⟨⟨c.dueDay,0⟩,right.quantity⟩]}

structure GrantedPart where
  time : Moment
  part : Subsidiary.Portion

private def Principal.grant [DecidableEq Party] (c : Principal Party) (cut : Moment) : Except Issue (Option GrantedPart) := do
  let some first := (← c.chain.transfersAt cut).head? | return none
  let f := c.chain.base
  let time := first.proposal.move.effective
  let before := {c.chain with base := {f with payments := f.payments.filter (fun row => row.time.before time)}}
  let remaining ← (before.atTime time).map (fun s => s.account.remaining+s.account.byIdentity)
  let lo := f.claim.quantity-remaining
  return some ⟨time,⟨lo,lo+first.quantity⟩⟩

/-- У взаимозаменяемых рублей одного срока нумерация служит для учёта.
Вначале идут погашенные до уступки, затем уступленная и оставшаяся доли.
Кто получил деньги и какую долю они погасили, устанавливает глава 4. -/
private def Principal.priceDuty [DecidableEq Party] (c : Principal Party) (cut : Moment) (grant : Option GrantedPart) :
    Except Issue (Discharge.Duty String Party) := do
  let f := c.chain.base
  let right := f.claim
  let late : Moment := ⟨c.dueDay+1,0⟩
  let ref := Damages.Ref.mk c.contract right.id "просрочка" right.debtor right.creditor late
  let schedule : Delay.Schedule String Party :=
    ⟨ref,f.opening,right.quantity,[⟨late,right.quantity⟩],[],cut⟩
  let mut ends := []
  let mut beforePaid := 0
  let mut sharePaid := 0
  let mut retainedPaid := 0
  for row in ← f.paymentRows cut do
    let a := (← c.chain.atTime row.time).account
    let credit := fun (entries : List (Delay.EndOfPerformance String Party)) (leg : String) (lo hi : Nat) =>
      if lo < hi then ⟨ref,leg ++ row.id,row.time,⟨lo,hi⟩,.performance,.decided true row.time⟩ :: entries else entries
    match grant.filter (fun g => !row.time.before g.time) with
    | none =>
      ends := credit ends "до уступки/" beforePaid a.discharged
      beforePaid := a.discharged
    | some g =>
      let share := g.part.hi-g.part.lo-a.holderBalance-a.byIdentity
      let retained := right.quantity-g.part.hi-a.retained
      ends := credit ends "уступлено/" (g.part.lo+sharePaid) (g.part.lo+share)
      ends := credit ends "сохранено/" (g.part.hi+retainedPaid) (g.part.hi+retained)
      sharePaid := share
      retainedPaid := retained
  if let some g := grant then
    for stage in ← c.chain.transfersAt cut do
      if stage.byIdentity > 0 then
        let stamp := stage.proposal.move.effective
        ends := ⟨ref,"ст. 413/" ++ stage.proposal.id,stamp,⟨g.part.hi-stage.byIdentity,g.part.hi⟩,
          .otherDischarge,.decided true stamp⟩ :: ends
  return ⟨{schedule,ends},true⟩

/-- Срез для расчёта остатка, процентов или последующего основания
прекращения. Адрес исходной обязанности сохраняется во всех проводках. -/
def Principal.snapshot [DecidableEq Party] (c : Principal Party) (cut : Moment) :
    Except Issue (Option GrantedPart × Discharge.Duty String Party) := do
  if !c.chain.base.claim.monetary || !(c.price.subject matches .money _) then throw .invalidScope
  let part ← c.grant cut
  return (part,← c.priceDuty cut part)

end Obligations.ClaimTransfer
