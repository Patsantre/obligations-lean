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

/-- Связь реестра с адресом обязанности и денежной единицей договора.
Идентификатор записи в реестре может отличаться от имени обязанности. -/
structure Denominated (Party Item : Type) where
  chain : Series String Party Item
  contract : String
  dueDay : Nat
  subject : Setoff.Subject
  duty : String

def Principal.denominated (c : Principal Party) : Denominated Party Setoff.Subject :=
  ⟨c.chain,c.contract,c.dueDay,c.chain.base.claim.item,c.chain.base.claim.id⟩

variable {Item : Type}

def Denominated.price (c : Denominated Party Item) : Setoff.Claim Party :=
  let right := c.chain.base.claim
  {target := ⟨c.contract,c.duty,right.debtor,right.creditor⟩,subject := c.subject,
   term := .dated [⟨⟨c.dueDay,0⟩,right.quantity⟩]}

structure GrantedPart where
  time : Moment
  part : Subsidiary.Portion

def Denominated.grant [DecidableEq Party] [DecidableEq Item] (c : Denominated Party Item) (cut : Moment) : Except Issue (Option GrantedPart) := do
  let some first := (← c.chain.transfersAt cut).head? | return none
  let f := c.chain.base
  let time := first.proposal.move.effective
  let before := {c.chain with base := {f with payments := f.payments.filter (fun row => row.time.before time)}}
  let remaining ← (before.atTime time).map (fun s => s.account.remaining+s.account.byIdentity)
  let lo := f.claim.quantity-remaining
  return some ⟨time,⟨lo,lo+first.quantity⟩⟩

def Denominated.line (c : Denominated Party Item) (cut : Moment)
    (ends : List (Delay.EndOfPerformance String Party)) : Discharge.Duty String Party :=
  let f := c.chain.base
  let right := f.claim
  let late : Moment := ⟨c.dueDay+1,0⟩
  let ref := Damages.Ref.mk c.contract c.duty "просрочка" right.debtor right.creditor late
  let schedule : Delay.Schedule String Party :=
    ⟨ref,f.opening,right.quantity,[⟨late,right.quantity⟩],[],cut⟩
  ⟨{schedule,ends},true⟩

/-- У взаимозаменяемых рублей одного срока нумерация служит для учёта.
Вначале идут погашенные до уступки, затем уступленная и оставшаяся доли.
Кто получил деньги и какую долю они погасили, устанавливает глава 4. -/
inductive PriceLeg where
  | prior | acquired | retained | identity
  deriving DecidableEq

structure PricePoint where
  leg : PriceLeg
  key : String
  time : Moment
  amount : Nat
  deriving DecidableEq

structure PriceCursor (Party : Type) where
  ends : List (Delay.EndOfPerformance String Party) := []
  last : PriceLeg → Nat := fun _ => 0

def PricePoint.span (x : PricePoint) (scope : Subsidiary.Portion) (previous : Nat) :
    Subsidiary.Portion :=
  match x.leg with
  | .prior => ⟨previous,x.amount⟩
  | .acquired => ⟨scope.lo+previous,scope.lo+x.amount⟩
  | .retained => ⟨scope.hi+previous,scope.hi+x.amount⟩
  | .identity => ⟨scope.hi-x.amount,scope.hi⟩

def PricePoint.label (x : PricePoint) :=
  match x.leg with
  | .prior => "до уступки/"
  | .acquired => "уступлено/"
  | .retained => "сохранено/"
  | .identity => "ст. 413/"

def PriceCursor.advance (ref : Damages.Ref String Party) (scope : Subsidiary.Portion)
    (s : PriceCursor Party) (x : PricePoint) : PriceCursor Party :=
  let p := x.span scope (s.last x.leg)
  let reason := if x.leg = .identity then Delay.EndReason.otherDischarge else .performance
  let post := if x.leg = .identity then decide (0 < x.amount) else decide (p.lo < p.hi)
  let ends := if post then
    ⟨ref,x.label ++ x.key,x.time,p,reason,.decided true x.time⟩ :: s.ends else s.ends
  ⟨ends,fun leg => if leg = x.leg then x.amount else s.last leg⟩

def Denominated.points (c : Denominated Party Item) (grant : Option GrantedPart)
    (id : String) (time : Moment) (a : Account String Party c.chain.base.claim.quantity) :
    List PricePoint :=
  match grant.filter (fun g => !time.before g.time) with
  | none => [⟨.prior,id,time,a.discharged⟩]
  | some g =>
    [⟨.acquired,id,time,g.part.hi-g.part.lo-a.holderBalance-a.byIdentity⟩,
     ⟨.retained,id,time,c.chain.base.claim.quantity-g.part.hi-a.retained⟩]

def Denominated.paymentPoints [DecidableEq Party] [DecidableEq Item]
    (c : Denominated Party Item) (grant : Option GrantedPart) :
    List (Entry String (Posting String Party Item)) → Except Issue (List PricePoint)
  | [] => .ok []
  | row :: rest => do
    let state ← c.chain.atTime row.time
    return c.points grant row.id row.time state.account ++ (← c.paymentPoints grant rest)

def Stage.identityPoint (s : Stage String Party) : PricePoint :=
  ⟨.identity,s.proposal.id,s.proposal.move.effective,s.byIdentity⟩

def Denominated.observations [DecidableEq Party] [DecidableEq Item]
    (c : Denominated Party Item) (cut : Moment) (grant : Option GrantedPart) :
    Except Issue (List PricePoint) := do
  let cash ← c.paymentPoints grant (← c.chain.base.paymentRows cut)
  if grant.isSome then return cash ++ (← c.chain.transfersAt cut).map Stage.identityPoint
  return cash

def Denominated.scope (c : Denominated Party Item) (grant : Option GrantedPart) : Subsidiary.Portion :=
  (grant.map GrantedPart.part).getD ⟨0,c.chain.base.claim.quantity⟩

def Denominated.render (c : Denominated Party Item) (cut : Moment) (grant : Option GrantedPart)
    (xs : List PricePoint) :=
  (xs.foldl (PriceCursor.advance (c.line cut []).case.schedule.ref (c.scope grant)) {}).ends

/-- Срез для расчёта остатка, процентов или последующего основания
прекращения. Адрес исходной обязанности сохраняется во всех проводках. -/
def Denominated.snapshot [DecidableEq Party] [DecidableEq Item] (c : Denominated Party Item) (cut : Moment) :
    Except Issue (Option GrantedPart × Discharge.Duty String Party) := do
  if !c.chain.base.claim.monetary || !(c.price.subject matches .money _) then throw .invalidScope
  let part ← c.grant cut
  return (part,c.line cut (c.render cut part (← c.observations cut part)))

theorem Denominated.snapshot_trace [DecidableEq Party] [DecidableEq Item]
    (c : Denominated Party Item) (cut : Moment) (g : Option GrantedPart)
    (d : Discharge.Duty String Party) (ok : c.snapshot cut = .ok (g,d)) :
    c.grant cut = .ok g ∧ ∃ xs, c.observations cut g = .ok xs ∧
      d = c.line cut (c.render cut g xs) := by
  unfold snapshot at ok
  split at ok
  · contradiction
  cases h : c.grant cut with
  | error => simp [h,bind,Except.bind,pure,Except.pure] at ok
  | ok part =>
    cases e : c.observations cut part with
    | error => simp [h,e,bind,Except.bind,pure,Except.pure] at ok
    | ok rows =>
      simp [h,e,bind,Except.bind,pure,Except.pure] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,rows,e,rfl⟩

theorem Denominated.snapshot_line [DecidableEq Party] [DecidableEq Item]
    (c : Denominated Party Item) (cut : Moment) (g : Option GrantedPart)
    (d : Discharge.Duty String Party) (ok : c.snapshot cut = .ok (g,d)) :
    ∃ ends, d = c.line cut ends := by
  obtain ⟨_,_,_,line⟩ := c.snapshot_trace cut g d ok
  exact ⟨_,line⟩

def Principal.price (c : Principal Party) := c.denominated.price

def Principal.snapshot [DecidableEq Party] (c : Principal Party) (cut : Moment) :=
  c.denominated.snapshot cut

end Obligations.ClaimTransfer
