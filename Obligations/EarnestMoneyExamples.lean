import Obligations.EarnestMoney

namespace Obligations.EarnestMoneyExamples
open EarnestMoney
open Surety (Moment)

private def t (day h : Nat) : Moment := ⟨day,h⟩
private def machine : Sale String String := ⟨"продавец","покупатель","машина",90000⟩
def sale : SaleRecord String String String := {
  id := "К", cash := "RUB", sale := machine
  formed := some (t 2 11), delivered := some (t 8 10)
  schedule := [⟨10,30000⟩,⟨20,30000⟩,⟨30,30000⟩], priceMatches := by decide}

def entry (basis : String) (payer recipient : String) (whenAt : Moment) (amount : Nat)
    (posting := Posting.underClause) : Payment String String :=
  ⟨basis,"RUB",payer,recipient,whenAt,amount,posting⟩
private def down := entry "К" "покупатель" "продавец" (t 4 9) 20000
private def rest := entry "К" "покупатель" "продавец" (t 10 12) 5000 .ordinaryPrice
private def written : Evidence := {writing := some (t 2 11,.earnest)}
def direct : File String String := {
  contract := "К", giver := machine.buyer, taker := machine.seller, cash := "RUB", purpose := .price
  payments := [("задаточная сумма",down),("обычный взнос",rest)], evidence := written}

private def nature (f : File String String) (now := t 10 18) :=
  (f.assess now).map fun q => (q.kind,q.paid,q.hasWrittenText,q.evidenceOfConclusion,
    q.security.any (·.covers f.giver),q.security.any (·.covers f.taker))
private def prices (f : File String String) (s := sale) (now := t 10 18) :=
  (f.saleAccount s now).map fun a =>
    (a.creditFromClause,a.remainingPrice,a.installments.map (·.due),a.installments.bind (·.claim (SaleAct.pay (Item := String))))
private def owed (n : Nat) := Money.paymentDuty machine.buyer machine.seller (SaleAct.pay (Item := String)) n

-- Одни и те же деньги и график. Письменный договор может молчать о
-- задатке; позже допустимые доказательства могут установить общую волю.
example :
    let silent := {direct with evidence := {writing := some (t 2 11,.unclear)}}
    let oral := {direct with evidence := {}}
    let proved := {oral with evidence := {finding := some (t 15 10,.earnest)}}
    nature direct (t 4 8) = .ok (.noPayment,0,true,none,false,false) ∧
    nature direct = .ok (.earnest,20000,true,some "К",true,true) ∧
    nature silent = .ok (.advance,20000,true,none,false,false) ∧
    nature oral = .ok (.advance,20000,false,none,false,false) ∧
    nature proved (t 15 9) = .ok (.advance,20000,false,none,false,false) ∧
    nature proved (t 15 10) = .ok (.earnest,20000,false,some "К",true,true) ∧
    prices direct sale (t 4 9) = .ok (20000,some 70000,none,none) ∧
    prices silent sale (t 4 9) = prices direct sale (t 4 9) ∧
    prices direct sale (t 10 11) = .ok (20000,some 70000,some 10000,owed 10000) ∧
    prices direct = .ok (20000,some 65000,some 5000,owed 5000) ∧
    prices silent = prices direct := by repeat' first | apply And.intro | rfl

example :
    let several := {direct with payments := direct.payments ++ [("задаточная сумма",down),
      ("другая сделка",{down with contract := "Д"}),("валюта",{down with cash := "USD"}),
      ("возврат аванса",{down with payer := machine.seller,recipient := machine.buyer})]}
    let contradiction := {direct with payments := direct.payments ++ [("задаточная сумма",{down with amount := 2})]}
    let mixed := {direct with payments := [("часть 1",{down with amount := 12000}),
      ("часть 2",{down with amount := 8000,posting := .ordinaryPrice})]}
    nature several = nature direct ∧ prices several = prices direct ∧
    nature contradiction = .error .record ∧ nature contradiction (t 4 8) = .ok (.noPayment,0,true,none,false,false) ∧
    nature mixed = .ok (.earnest,12000,true,some "К",true,true) ∧
    prices mixed = .ok (12000,some 70000,some 10000,owed 10000) := by repeat' first | apply And.intro | rfl

def future := {sale with formed := some (t 8 9),delivered := some (t 12 11)}

example :
    let later := {direct with
      evidence := {finding := some (t 15 10,.earnest)}
      payments := direct.payments ++ [("доплата задатка",{down with atTime := t 16 10, amount := 10000})]}
    let atDate := fun issued known => (later.assessThrough issued known).map fun q => (q.kind,q.paid)
    atDate (t 4 9) (t 10 18) = .ok (.advance,20000) ∧
    atDate (t 4 9) (t 16 18) = .ok (.earnest,20000) ∧
    atDate (t 16 10) (t 16 18) = .ok (.earnest,30000) ∧
    atDate (t 16 10) (t 15 10) = .error .chronology := by repeat' first | apply And.intro | rfl

def promise (fromSeller := false) : File String String :=
  let giver := if fromSeller then machine.seller else machine.buyer
  let taker := if fromSeller then machine.buyer else machine.seller
  {contract := "П", giver, taker, cash := "RUB", purpose := .conclude "К" (some true)
   evidence := written, payments := [("выплата",entry "П" giver taker (t 4 9) 20000)]}
private def settle (f : File String String) (now : Moment) (rule := NonpayerRule.ordinary) :=
  (f.saleAccount future now rule).map fun a =>
    (a.qualification.kind,a.heldForConclusion,a.creditFromClause,a.remainingPrice,a.refundDue,a.otherDisposition)
private def back (n : Nat) := Money.paymentDuty machine.buyer machine.seller id n

example :
    let buyer := promise
    let seller := promise true
    let unilateral := {seller with preliminaryPromisors := .takerOnly}
    let paidBack := {seller with payments := seller.payments ++ [
      ("возврат",entry "П" machine.buyer machine.seller (t 8 12) 7000 .refundOfEarnest)]}
    nature buyer = .ok (.earnest,20000,true,some "П",true,true) ∧
    nature unilateral = .ok (.earnest,20000,true,some "П",false,true) ∧
    settle buyer (t 8 8) = .ok (.earnest,20000,0,none,none,0) ∧
    settle seller (t 8 8) = .ok (.earnest,20000,0,none,none,0) ∧
    settle buyer (t 8 9) = .ok (.earnest,0,20000,some 70000,none,0) ∧
    settle seller (t 8 9) = .ok (.earnest,0,0,some 90000,back 20000,0) ∧
    settle paidBack (t 8 12) = .ok (.earnest,0,0,some 90000,back 13000,0) ∧
    settle seller (t 8 9) .otherDisposition = .ok (.earnest,0,0,some 90000,none,20000) ∧
    settle seller (t 8 9) .interpretationRequired = .error .disposition := by repeat' first | apply And.intro | rfl

example :
    let closed := {promise with purpose := .conclude "К" (some false)}
    let uncertain := {promise with purpose := .conclude "К" none}
    let unsupported := {promise with evidence := {}}
    let prematurelyReturned := {(promise true) with payments := (promise true).payments ++ [
      ("возврат",entry "П" machine.buyer machine.seller (t 7 10) 7000 .refundOfEarnest)]}
    settle closed (t 8 9) = .ok (.unallocated,0,0,some 90000,none,20000) ∧
    settle uncertain (t 8 9) = .error .specialLaw ∧
    settle unsupported (t 8 9) = .ok (.unallocated,0,0,some 90000,none,20000) ∧
    prices promise {future with id := "посторонняя продажа"} = .error .wrongContract ∧
    prices promise {future with sale := {machine with buyer := "другой"}} = .error .parties ∧
    prices direct {sale with formed := some (t 5 9)} = .error .chronology ∧
    settle prematurelyReturned (t 8 9) = .error .record ∧
    prices {direct with payments := [("сверх цены",{down with amount := 90001})]} = .error .overpayment := by
  repeat' first | apply And.intro | rfl

end Obligations.EarnestMoneyExamples
