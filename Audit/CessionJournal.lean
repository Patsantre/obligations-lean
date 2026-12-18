import Obligations.AssignedSetoff
import Obligations.CessionAdmission
import Obligations.Consistency

/-!
Гл. 4 §§ 4, 7 и гл. 6 §§ 4, 6. Два денежных долга, один платёж до уступки,
одна частичная уступка и одно заявление. Все документы имеют один источник.
В журнале нет полей для исхода проверки, размера зачёта или остатка.
-/
namespace Obligations.Audit.Cession
open Surety (Moment)
open AssignedSetoff (Reading)

def day (n : Nat) : Moment := ⟨n,0⟩

-- Роли, предмет и ключи фиксированы на всём семействе.
def debtor := 10
def seller := 20
def buyer := 30
def third := 40
def contract := "supply"
def right := "price"
def sale := "cession"
def paymentId := "cash-1"
def unit : Setoff.Subject := .money "R"
def offsetId := "setoff-1"

inductive Sender where | old | new | other deriving DecidableEq, Repr

def Sender.party : Sender → Nat
  | .old => seller
  | .new => buyer
  | .other => third

structure Journal where
  face : Nat := 100
  paid : Nat := 10
  share : Nat := 60
  counter : Nat := 50
  cap : Nat := 40
  arisen : Nat := 9
  sender : Sender := .old
  /-- Возможны вручение в день 10, доказанное невручение либо отсутствие сведений. -/
  receipt : Option Bool := some true
  learned : Moment := day 10
  lawBan : Bool := false
  specialConsent : Bool := false
  covenant : Bool := false
  consent : Bool := false

abbrev Input := Consistency.Assessment Journal Reading

def atCut (j : Journal) (r : Reading := .sarbash2016) (seen : Nat := 20) : Input :=
  ⟨j,day 20,day seen,r⟩

structure Admissible (a : Input) : Prop where
  cut : a.cut = day 20
  seen : a.knownThrough.before a.cut = false
  evidence : a.history.learned.before (day 10) = false
  paid : 0 < a.history.paid
  positive : 0 < a.history.share
  part : a.history.paid + a.history.share < a.history.face
  active : 0 < a.history.counter
  opens : 1 ≤ a.history.arisen
  schedule : a.history.arisen ≤ 13

def visible (a : Input) : Option Bool :=
  if a.knownThrough.before a.history.learned then none else a.history.receipt

def proposal (j : Journal) : ClaimTransfer.Proposal String Nat :=
  { id := sale, move := ⟨right,debtor,seller,buyer,day 6⟩, route := .agreement true true,
    consent := if j.consent then some ⟨sale,debtor,buyer,day 5⟩ else none }

def letter (j : Journal) (receipt : Option Bool) : ClaimTransfer.Notice String Nat :=
  let p := proposal j
  { deal := p.id, right := p.move.right, sender := j.sender.party,
    addressedTo := p.move.debtor, namedCreditor := p.move.toParty,
    identifiesScope := true, form := .signedPaper, sent := day 10,
    delivery := match receipt with
      | some true => .received (day 10)
      | some false => .notDelivered
      | none => .unproved }

def cash (j : Journal) : ClaimTransfer.Entry String (ClaimTransfer.Posting String Nat Setoff.Subject) :=
  ⟨right,paymentId,day 3,.pay ⟨debtor,seller,unit,j.paid,false⟩⟩

def admission (a : Input) : ClaimTransfer.Admission.Case String Nat Setoff.Subject :=
  let j := a.history
  { ledger := {
      claim := ⟨right,debtor,seller,unit,j.face,true,.ordinary⟩,
      opening := day 1, completeThrough := a.cut, proposal := proposal j,
      terms := {assignmentForbidden := j.lawBan,
                absentStatutoryConsent := if j.specialConsent then some .noTransfer else none},
      scope := {principal := .amount j.share}, notices := [letter j (visible a)],
      payments := [cash j] },
    covenant := if j.covenant then .prohibition else .none, consequence := .noTransfer }

def principal (f : ClaimTransfer.File String Nat Setoff.Subject) : AssignedSetoff.Case Nat :=
  {contract, dueDay := 4, chain := {base := f}}

-- В этой семье основание сразу порождает требование до востребования.
def duty (a : Input) : Discharge.Duty String Nat :=
  ⟨{schedule := ⟨⟨"advance","refund","return",seller,debtor,day 13⟩,
     day a.history.arisen,a.history.counter,[],[],a.cut⟩},true⟩

def book (a : Input) : Discharge.Book String Nat := {duties := [duty a]}

def basis (a : Input) : AssignedSetoff.Basis Nat :=
  ⟨"refund-source",(duty a).target,day a.history.arisen,true⟩

def declaration (a : Input) (c : AssignedSetoff.Case Nat) : Setoff.Notice Nat :=
  { id := offsetId, active := {target := (duty a).target,subject := unit,term := .onDemand none},
    passive := c.price, declarant := debtor, recipient := buyer,
    delivery := .received a.cut.day, limit := some a.history.cap }

inductive Failure where
  | admission (why : ClaimTransfer.Admission.Problem)
  | setoff (why : AssignedSetoff.Issue)
  | undelivered
  deriving DecidableEq

/-- Полный расчёт на старом интерфейсе с выпиской, к которой применена гл. 4 § 7. -/
def execute (a : Input) (d : ClaimTransfer.Admission.Case String Nat Setoff.Subject)
    (b : Discharge.Book String Nat) (g : AssignedSetoff.Basis Nat)
    (edit : Setoff.Notice Nat → Setoff.Notice Nat := id) :
    Except Failure (ClaimTransfer.Admission.Review Nat × AssignedSetoff.Result Nat) := do
  let report ← (d.review a.cut).mapError Failure.admission
  let file ← (d.fileThrough a.cut a.cut).mapError Failure.admission
  let c := principal file
  let some r ← (AssignedSetoff.assess c b g (edit (declaration a c)) a.reading).mapError Failure.setoff
    | throw .undelivered
  return (report,r)

def run (a : Input) := execute a (admission a) (book a) (basis a)

structure Totals where
  compliant : Bool
  transferred : Nat
  applied : Nat
  old : Nat
  new : Nat
  active : Nat
  deriving DecidableEq, Repr

/-- При несостоявшейся уступке держатель остатка — цедент.
Поля retained и holderRemaining имеют разные роли. -/
def totals (a : Input) (p : ClaimTransfer.Admission.Review Nat × AssignedSetoff.Result Nat) : Totals :=
  let r := p.2
  let transferred := r.holder == buyer
  ⟨p.1.approvalsAndCovenantsMet,if transferred then r.holderBefore else 0,r.applied,
    if transferred then r.retained else r.retained + r.holderRemaining,
    if transferred then r.holderRemaining else 0,a.history.counter - r.applied⟩

def observe (a : Input) := (run a).map (totals a)

end Obligations.Audit.Cession
