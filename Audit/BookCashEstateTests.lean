import Audit.BookCashEstateJoint
import Audit.BookCashRaceTests

namespace Obligations.Audit.BookCashEstateTests
open BookCash BookCashTests DebtAssumption BookCashRaceTests
open BookCashSaleTests (sale)
open ClaimTransfer (Entry)

def journal : List (Entry String (Posting String String Unit)) :=
  [⟨"поставка","до замены",⟨5,1⟩,.external ⟨"Д","фонд",(),100,.principal⟩⟩,
   ⟨"поставка","после замены",⟨6,1⟩,.external ⟨"новый","фонд",(),150,.principal⟩⟩]

def u : Shift String String :=
  ⟨"перевод","новый",⟨false,false,false⟩,.debtors,⟨5,0⟩,some ⟨6,0⟩,none,
   ⟨7,0⟩,⟨7,0⟩,journal,"встречное",120,"документы",.perform "передать документы",
   ⟨6,2⟩,none,[]⟩

def h : Estate String String :=
  ⟨"наследство","наследник",some 400,⟨8,0⟩,⟨9,0⟩,⟨10,0⟩,⟨10,0⟩,
   [⟨"часть",⟨9,1⟩,100⟩],[⟨"другой долг",⟨9,2⟩,50⟩]⟩

def shift (plan : Shift String String) :=
  evaluateShift d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
    (totals 300) plan (some 16) true .protectedThirdParty report

def chain (heir : Estate String String) :=
  estateRun d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
    (totals 300) u (some 16) true .protectedThirdParty report heir

def amount (heir : Estate String String) := (chain heir).bind fun ans =>
  ans.2.2.toOption.map fun row => (row.afterPayments,row.recoverable)


def b := ((shift u).get (by rfl)).1
def v := ((shift u).get (by rfl)).2
def answer := ((chain h).get (by rfl)).2.2

theorem together :
    ∃ o, refusalLaw d days refusalCase o ∧
      succession d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
        (totals 300) u (some 16) true .protectedThirdParty report b v h answer := by
  obtain ⟨o,w⟩ := refusal d cash a z days refusalCase admitted separate
  refine ⟨o,w,?_⟩
  apply (estate_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt
    (totals 300) u (some 16) true .protectedThirdParty report b v h admitted answer).mp
  rfl

example : b.account.remaining = 450 ∧ creditedAfter (totals 300) b = 250 ∧
    v.mode = .replacement ∧ v.effective = some ⟨6,0⟩ ∧ amount h = some (350,some 250) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : (chain {h with value := none}).map (fun ans => ans.2.2) = some (.error .valuation) ∧
    (chain {h with value := some 120}).map (fun ans => ans.2.2) = some (.error .capacity) ∧
    amount {h with other := []} = some (350,some 300) := ⟨rfl,rfl,rfl⟩

def f := file d cash a (reg 300) sale (totals 300) u
def old : ClaimTransfer.Claim String String Unit := ⟨"встречное","фонд","Д",(),120,true,.ordinary⟩
def defence (t : Surety.Moment) : Objection String String :=
  ⟨"поставка","поставка","фонд",t,.individual "Д"⟩

example : f.setoff "новый" old 120 true u.cut u.known = .ok ⟨.belongsToAnother,450,120⟩ ∧
    f.canInvoke "новый" (defence ⟨5,2⟩) u.cut u.known = .ok true ∧
    f.canInvoke "новый" (defence ⟨6,0⟩) u.cut u.known = .ok false ∧
    act d cash a (reg 300) sale (totals 300) u =
      .ok (some ⟨"новый","фонд",.perform "передать документы"⟩) := ⟨rfl,rfl,rfl,rfl⟩

def noConsent := {u with consent := none,journal := journal.take 1}
def pending := {u with excluded := [⟨.act "документы",.contract,⟨6,0⟩,⟨8,0⟩⟩]}
def replay := {u with journal := [⟨"поставка","платёж",⟨6,1⟩,
  .external ⟨"новый","фонд",(),150,.principal⟩⟩]}

example : (shift noConsent).map (fun q => (q.1.account.remaining,q.2.mode)) = some (600,.originalOnly) ∧
    act d cash a (reg 300) sale (totals 300) pending = .error .evidence ∧
    shift replay = none ∧ chain {h with other := [⟨"до замены",⟨9,2⟩,50⟩]} = none :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashEstateTests
