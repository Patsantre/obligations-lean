import Audit.BookDeposit
namespace Obligations.Audit.BookDeposit
open Consistency Composition EarnestMoney EarnestMoney.Settlement
open Surety (Moment)
variable {P : Type} [DecidableEq P]

open SecurityPayment
variable (l : Ledger P)

def position : Security.Position String P :=
  let balance := l.price - l.plan.paid
  ⟨l.contract,l.buyer,l.seller,.contract,balance,balance,Nat.le_refl _⟩

def terms : SecurityPayment.Terms String P :=
  {id := l.plan.agreement,giver := l.buyer,holder := l.seller,asset := .money "RUB",
   starts := stamp l 2,initial := l.plan.cash,
   rules := [{debt := l.contract,condition := "срок",mode := .onInstruction}]}

def account : DebtAccount String P := {debt := Debt.ofPosition (position l) "RUB"}

def opening : State String P :=
  {fund := {received := l.plan.cash,held := l.plan.cash,balanced := by simp},
   debts := [(l.contract,account l)],facts := ["срок"]}

def allowed (requested : Nat) := min l.plan.cash (min (l.price - l.plan.paid) requested)

def invariant (s : State String P) (requested : Nat) :=
  s.fund.used = allowed l requested ∧ s.fund.held + s.fund.used = l.plan.cash ∧
  ∃ d, s.debts.lookup l.contract = some d ∧ d.debt.id = l.contract ∧
    eligibleDebt (terms l) d.debt = true ∧ d.inPosition = 0 ∧
    l.plan.paid + s.fund.used + d.remaining = l.price ∧ d.outstanding = d.remaining

theorem initial (bounded : l.plan.paid ≤ l.price) : invariant l (opening l) 0 := by
  obtain ⟨due,full⟩ := ofPositionBalances (position l) "RUB"
  refine ⟨by simp [opening,allowed],rfl,account l,?_,rfl,?_,rfl,?_,?_⟩
  · simp [opening,List.lookup]
  · simp [eligibleDebt,account,terms,Debt.ofPosition,position]
  · change l.plan.paid + 0 + (account l).remaining = l.price
    have read : (account l).remaining = l.price - l.plan.paid := due
    omega
  · exact full.trans due.symm

def step (s : State String P) (n : Nat) := s.applyCredit (terms l) l.contract n

def visit (s : State String P) (i n : Nat) :=
  ∃ d, s.debts.lookup l.contract = some d ∧
    Witness SecurityFundConsistency.model
      ⟨⟨s,terms l,l.contract,d,n⟩,stamp l i,stamp l i,()⟩ (step l s n)

theorem advance (s : State String P) (i total n : Nat) (prior : invariant l s total) :
    visit l s i n ∧ invariant l (step l s n) (total+n) := by
  obtain ⟨spent,held,d,found,key,eligible,zero,price,full⟩ := prior
  have overlap : d.inPosition ≤ d.directlyPaid + d.fromFund + d.dischargedOtherwise := by
    rw [zero]; exact Nat.zero_le _
  let a : Assessment (SecurityFundConsistency.Entry String P) Unit :=
    ⟨⟨s,terms l,l.contract,d,n⟩,stamp l i,stamp l i,()⟩
  obtain ⟨v,w⟩ := SecurityFundConsistency.credit_realizable a ⟨found,key,overlap⟩
  have eq : step l s n = v := w.2 () () (.posted _) rfl
  subst v
  refine ⟨⟨d,found,w⟩,?_⟩
  obtain ⟨q,read,due,left,stock,used,_⟩ := creditBalances s (terms l) l.contract n d found key overlap
  have row := creditLookup s (terms l) l.contract n d found key
  have same := Option.some.inj (read.symm.trans row)
  have keep : q.debt = d.debt ∧ q.inPosition = 0 := by rw [same]; exact ⟨rfl,zero⟩
  simp only [eligible,if_true] at due left stock used
  unfold invariant step allowed
  unfold allowed at spent
  refine ⟨by omega,by omega,q,read,(congrArg Debt.id keep.1).trans key,keep.1.symm ▸ eligible,keep.2,by omega,by omega⟩

def run (s : State String P) (rows : List (String × Nat)) :=
  rows.foldl (fun st row => step l st row.2) s

def requested (rows : List (String × Nat)) (total : Nat) := rows.foldl (fun sum row => sum + row.2) total

def trace (s : State String P) (i : Nat) : List (String × Nat) → Prop
  | [] => True
  | row :: tail => visit l s i row.2 ∧ trace (step l s row.2) (i+1) tail

theorem execute (s : State String P) (i total : Nat) (rows : List (String × Nat))
    (ok : invariant l s total) :
    trace l s i rows ∧ invariant l (run l s rows) (requested rows total) := by
  induction rows generalizing s i total with
  | nil => exact ⟨trivial,ok⟩
  | cons row rest ih =>
    obtain ⟨w,valid⟩ := advance l s i total row.2 ok
    obtain ⟨chain,inv⟩ := ih _ (i+1) _ valid
    exact ⟨⟨w,chain⟩,inv⟩

end Obligations.Audit.BookDeposit
