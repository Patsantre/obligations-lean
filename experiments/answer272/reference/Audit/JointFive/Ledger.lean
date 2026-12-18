import Audit.BookGuarantorLimit
import Audit.BookGuarantorTests

/-!
Два требования одного кредитора и один общий предел. Срез охватывает
просроченную основную сумму. Дата поступления и дата получения сведений
задаются раздельно. Документ с остатками можно только сверить с расчётом.
-/
namespace Obligations.Audit.JointFive.Ledger
open Surety

structure TermsFile where
  agreement : Nat
  debtor : Nat
  creditor : Nat
  guarantor : Nat
  maxTotal : Nat
  first : Nat
  firstFace : Nat
  second : Nat
  secondFace : Nat
  starts : Nat := 1
  matures : Nat := 2
  deriving DecidableEq, Repr

structure View where
  cut : Moment
  known : Moment
  deriving DecidableEq

/-- Отдельно обозначены деньги должника, исполнение по данному
поручительству, зачёт и деньги иного лица, зачисленные в долг. -/
inductive Channel where
  | debtor
  | surety (contract : Nat)
  | offset
  | thirdParty
  deriving DecidableEq, Repr

structure Payment where
  ticket : Nat
  debt : Nat
  payer : Nat
  channel : Channel
  paid : Nat
  date : Moment
  learned : Moment
  deriving DecidableEq

def Payment.visible (v : View) (r : Payment) : Bool :=
  !v.cut.before r.date && !v.known.before r.learned

def Payment.authorized (p : TermsFile) (r : Payment) : Bool :=
  (r.debt == p.first || r.debt == p.second) &&
  p.starts ≤ r.date.day && !r.learned.before r.date &&
  match r.channel with
  | .debtor | .offset => r.payer == p.debtor
  | .surety id => id == p.agreement && r.payer == p.guarantor
  | .thirdParty => r.payer != p.debtor && r.payer != p.creditor && r.payer != p.guarantor

def Payment.receipt (r : Payment) : Receipt Nat :=
  ⟨r.debt,r.date.day,.principal,r.paid,match r.channel with
    | .surety id => some id
    | _ => none⟩

def visible (v : View) (xs : List Payment) := xs.filter (Payment.visible v)
def journal (v : View) (xs : List Payment) := (visible v xs).map Payment.receipt

def TermsFile.terms (p : TermsFile) : Terms Nat Nat :=
  {BookGuarantor.general with
    id := p.agreement,debtor := p.debtor,creditor := p.creditor,
    surety := p.guarantor,effectiveFrom := p.starts,totalPaymentLimit := some p.maxTotal}

def TermsFile.schedule (p : TermsFile) (id face : Nat) : Security.Installments Nat Nat :=
  ⟨id,p.debtor,p.creditor,p.starts,face,[⟨p.matures,face⟩],Nat.zero_add _,[]⟩

def due (p : TermsFile) (v : View) (rs : List (Receipt Nat)) (debt face : Nat) :=
  loanDebt (p.schedule debt face) .binding {} v.cut.day rs

structure Statement where
  terms : TermsFile
  view : View
  firstLeft : Nat
  secondLeft : Nat
  room : Nat
  deriving DecidableEq

def Statement.openTotal (s : Statement) := s.firstLeft + s.secondLeft
def Statement.collectible (s : Statement) := min s.openTotal s.room
def Statement.unsecured (s : Statement) := s.openTotal - s.collectible
def Statement.values (s : Statement) :=
  [s.firstLeft,s.secondLeft,s.room,s.collectible,s.unsecured]

def rebuild (p : TermsFile) (v : View) (xs : List Payment) : Statement :=
  let rs := journal v xs
  let a := due p v rs p.first p.firstFace
  let b := due p v rs p.second p.secondFace
  let limit := (p.terms.remainingLimit v.cut.day rs).getD 0
  ⟨p,v,a.overduePrincipal,b.overduePrincipal,limit⟩

def posted (p : TermsFile) (v : View) (xs : List Payment) : Except Issue Nat :=
  let rs := journal v xs
  p.terms.amount v.cut.day [due p v rs p.first p.firstFace, due p v rs p.second p.secondFace] rs

inductive Problem where
  | calendar
  | identities
  | repeatedReceipt
  | invalidLink
  | excess
  | staleStatement
  deriving DecidableEq, Repr

/-- Проверяем только данные до построения выписки. Погашения уже состоялись.
В этой области нет переплаты, дополнительных санкций и нераспределённых поступлений. -/
def accept (p : TermsFile) (v : View) (xs : List Payment) : Except Problem Unit := do
  if v.known.before v.cut || p.matures < p.starts || v.cut.day ≤ p.matures then
    throw .calendar
  if p.first == p.second || p.terms.check.toOption.isNone then throw .identities
  let active := visible v xs
  if (active.map Payment.ticket).eraseDups.length != active.length then
    throw .repeatedReceipt
  unless active.all (Payment.authorized p) do throw .invalidLink
  let rs := journal v xs
  if p.firstFace < received rs v.cut.day (fun r => r.debt == p.first) ||
      p.secondFace < received rs v.cut.day (fun r => r.debt == p.second) ||
      p.maxTotal < received rs v.cut.day (fun r => r.under == some p.agreement) then
    throw .excess

def reconcile (fresh : Statement) (doc : Option Statement) : Except Problem Statement :=
  match doc with
  | none => .ok fresh
  | some written => if written == fresh then .ok fresh else .error .staleStatement

def assess (p : TermsFile) (v : View) (xs : List Payment) (doc : Option Statement := none) :
    Except Problem Statement :=
  match accept p v xs with
  | .error problem => .error problem
  | .ok () => reconcile (rebuild p v xs) doc

def day (d : Nat) : Moment := ⟨d,0⟩
def pair : TermsFile := ⟨100,0,1,2,90,7,70,8,80,1,2⟩

def contribution (p : TermsFile) (id debt amount : Nat) (t : Moment) (insured : Bool) :
    Payment :=
  ⟨id,debt,if insured then p.guarantor else p.debtor,
    if insured then .surety p.agreement else .debtor,amount,t,t⟩

end Obligations.Audit.JointFive.Ledger
