import Audit.BookDepositFund
namespace Obligations.Audit.BookDeposit
open Consistency Composition EarnestMoney EarnestMoney.Settlement
open Surety (Moment)
variable {P : Type} [DecidableEq P]

open SecurityPayment
variable (l : Ledger P)

/-- Сверка на дату среза. Позиция уже созрела. В графике отражён только
перенесённый рублёвый остаток цены, без повторного ввода старых платежей. -/
def sale : SaleRecord String P Unit :=
  ⟨l.contract,"RUB",⟨l.seller,l.buyer,(),l.price⟩,some l.cut,some l.cut,
    [⟨l.cut.day,l.price⟩],by simp [Sale.priceRubles]⟩

def row (id : String) (i : Nat) (event : SecurityPayment.Event String P) :
    SecurityPayment.Entry String P := ⟨l.plan.agreement,id,stamp l i,event⟩

def commands (i : Nat) : List (String × Nat) → List (SecurityPayment.Entry String P)
  | [] => []
  | (key,n)::tail => row l key i (.instruct l.seller l.contract n) :: commands (i+1) tail

def journal : SecurityPayment.File String P :=
  ⟨terms l,[row l "срез цены" 2 (.arises (account l).debt),
    row l l.plan.fundId 3 (.receipt ⟨l.buyer,l.seller,.money "RUB",l.plan.cash,.fund⟩),
    row l "наступление срока" 4 (.fact "срок")] ++ commands l 5 l.plan.instructions⟩

def keys := l.plan.clauseId :: (journal l).journal.map SecurityPayment.Entry.id

def valid (past : List String) :=
  l.buyer ≠ l.seller ∧ l.plan.paid ≤ l.price ∧
  (keys l).eraseDups.length = (keys l).length ∧ (keys l).all (fun id => !past.contains id) = true

instance validDecidable (past : List String) : Decidable (valid l past) := by
  unfold valid
  infer_instance

structure Totals where
  used : Nat
  left : Nat
  due : Nat
  balance : Nat
  deriving DecidableEq, Repr

def amounts (contract : String) (s : State String P) : Option Totals :=
  (s.debts.lookup contract).map fun d => ⟨s.fund.used,s.fund.held,d.remaining,d.outstanding⟩

def result := run l (opening l) l.plan.instructions
def spent := allowed l (requested l.plan.instructions 0)
def totals : Totals :=
  let balance := l.price - l.plan.paid - spent l
  ⟨spent l,l.plan.cash - spent l,balance,balance⟩

theorem summary (ok : l.plan.paid ≤ l.price) :
    trace l (opening l) 5 l.plan.instructions ∧
    amounts l.contract (result l) = some (totals l) ∧
    l.plan.paid + (totals l).used + (totals l).due = l.price ∧
    (totals l).used + (totals l).left = l.plan.cash := by
  obtain ⟨chain,inv⟩ := execute l _ 5 0 l.plan.instructions (initial l ok)
  change invariant l (result l) _ at inv
  obtain ⟨used,held,d,read,_,_,_,price,full⟩ := inv
  change (result l).fund.used = spent l at used
  refine ⟨chain,?_,?_,?_⟩
  · simp only [amounts,read,Option.map,totals,Option.some.injEq,Totals.mk.injEq]
    omega
  · change l.plan.paid + spent l + (l.price - l.plan.paid - spent l) = l.price
    omega
  · change spent l + (l.plan.cash - spent l) = l.plan.cash
    omega

structure SaleView (P : Type) where
  classification : Qualification String P
  credited : Nat
  remaining : Option Nat
  contract : String
  buyer : P
  seller : P
  full : Nat
  due : Nat
  deriving DecidableEq

def saleView : Option (SaleView P) := do
  let q ← ((file l).saleAccount (sale l) (stamp l 2)).toOption
  let d ← q.installments
  return ⟨q.qualification,q.creditFromClause,q.remainingPrice,d.id,d.debtor,d.creditor,d.balance,d.due⟩

def expected : SaleView P := ⟨qualification l,l.plan.paid,some (position l).balance,l.contract,l.buyer,l.seller,
  (position l).balance,(position l).due⟩

@[noinline, nospecialize] private def atStamp {K : Type} [DecidableEq K]
    (book : SecurityPayment.File K P) (t : Moment) := book.atTime t

def closingView := (atStamp (journal l) (stamp l (5+l.plan.instructions.length))).toOption

/-- left объединяет остаток до закрытия и сумму к возврату после закрытия.
Фактических выдач из фонда в этом журнале нет. -/
def ledgerView : Option Totals := do
  let s ← closingView l
  let a ← amounts l.contract s
  if s.fund.returned = 0 ∧ s.fund.received = l.plan.cash ∧
      (if a.due = 0 then s.closed = true ∧ s.fund.held = 0
       else s.closed = false ∧ s.fund.toReturn = 0) then
    some {a with left := s.fund.held + s.fund.toReturn}
  else none

def verify (past : List String) : Option Totals :=
  if valid l past ∧ saleView l = some (expected l) ∧ ledgerView l = amounts l.contract (result l) then
    ledgerView l
  else none

def settled (past : List String) (out : Totals) :=
  valid l past ∧ priceLaw l ∧ saleView l = some (expected l) ∧
  trace l (opening l) 5 l.plan.instructions ∧ ledgerView l = some out ∧
  amounts l.contract (result l) = some out ∧ out = totals l ∧
  l.plan.paid + out.used + out.due = l.price ∧ out.used + out.left = l.plan.cash

theorem verify_exact (past : List String) (out : Totals) :
    verify l past = some out ↔ settled l past out := by
  unfold verify
  constructor
  · intro test
    split at test
    · rename_i checks
      obtain ⟨valid,price,books⟩ := checks
      obtain ⟨chain,eq,one,two⟩ := summary l valid.2.1
      have same := Option.some.inj (test.symm.trans (books.trans eq))
      subst out
      exact ⟨valid,price_read l valid.1,price,chain,test,eq,rfl,one,two⟩
    · contradiction
  · rintro ⟨valid,_,price,_,read,computed,_⟩
    rw [if_pos ⟨valid,price,read.trans computed.symm⟩,read]

end Obligations.Audit.BookDeposit

namespace Obligations.Audit.BookDeposit
variable {P : Type} [DecidableEq P] {l : Ledger P} {past : List String} {out : Totals}

theorem disposition (yes : settled l past out) :
    ∃ s, closingView l = some s ∧ s.fund.returned = 0 ∧ s.fund.received = l.plan.cash ∧
      s.fund.used = out.used ∧
      (if out.due = 0 then s.closed = true ∧ s.fund.held = 0 ∧ s.fund.toReturn = out.left
       else s.closed = false ∧ s.fund.toReturn = 0 ∧ s.fund.held = out.left) := by
  have read := yes.2.2.2.2.1
  unfold ledgerView at read
  cases h : closingView l with
  | none => simp [h] at read
  | some s =>
    simp only [h,Option.bind_eq_bind,Option.bind,amounts,Option.map] at read
    cases d : s.debts.lookup l.contract with
    | none => simp [d] at read
    | some debt =>
      simp only [d] at read
      split at read <;> rename_i condition <;> split at read <;> try contradiction
      all_goals
        rename_i checks
        obtain ⟨zero,received,status,part⟩ := checks
        cases read
        exact ⟨s,rfl,zero,received,rfl,by simp [condition,status,part]⟩

theorem same_total {other : Plan} {otherPast : List String} {otherOut : Totals}
    (one : settled l past out) (two : settled {l with plan := other} otherPast otherOut)
    (price : l.plan.paid = other.paid) (fund : l.plan.cash = other.cash)
    (orders : requested l.plan.instructions 0 = requested other.instructions 0) :
    out = otherOut := by
  rw [one.2.2.2.2.2.2.1,two.2.2.2.2.2.2.1]
  simp [totals,spent,allowed,price,fund,orders]

end Obligations.Audit.BookDeposit
