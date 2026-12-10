import Obligations.AssumedSecurity
import Obligations.DebtAssumptionExamples

namespace Obligations.AssumedRightsExamples
open DebtAssumption
open Surety (Moment)
private abbrev F := File String String String
private def t (day : Nat) (clock := 18) : Moment := ⟨day,clock⟩
private def joint := DebtAssumptionExamples.automobileAssumption .ordinary
private def sub := DebtAssumptionExamples.automobileAssumption .release
private def r := sub.agreement.ref
private def whole : Rights String String := ⟨r,[]⟩
private def exceptFor (right : RightKind String) (basis := ExceptionBasis.contract) : Rights String String :=
  ⟨r,[⟨right,basis,t 14 10,t 14 10⟩]⟩
private def note : SideDuty String String String := ⟨r.contract,r.debt,"акт",
  ⟨r.original,r.creditor,.perform "передать техническую документацию"⟩,t 17,none⟩
private def act (f : F) (rights := whole) (dut := note) (day := 19) := f.incomingAct rights dut (t day) (t 25)
private def duty (who : String) (qty : Nat) : Option (Obligation String Nat) := some ⟨who,r.creditor,.perform qty⟩
private def early : EarlyCall String String := {
  contract := r.contract,debt := r.debt,clause := "досрочная оплата",creditor := r.creditor,recipient := r.incoming,
  trigger := some (t 14),sent := t 15,delivery := .received (t 16 9),proved := t 16 9,
  allowance := .calendarDays 2 (by decide)}
private def earlyDebt (rights : Rights String String) (c : EarlyCall String String) (day : Nat) :=
  sub.incomingPrincipal rights (some c) (t day) (t 25) (fun _ n => n)
private def accel := RightKind.acceleration early.clause
private def oldCall := {early with
  trigger := some (t 9),sent := t 10,recipient := r.original,
  delivery := .deemed (t 12 9),proved := t 12 9}
example :
    act sub = .ok (some {note.duty with debtor := r.incoming}) ∧
    act sub whole note 16 = .ok none ∧ act sub whole {note with performed := some (t 18)} = .ok none ∧
    act joint (exceptFor (.act note.id) .nature) = .ok none ∧
    act sub (exceptFor (.interest note.id)) = .ok (some {note.duty with debtor := r.incoming}) ∧
    earlyDebt whole early 17 = .ok none ∧ earlyDebt whole early 18 = .ok (duty r.incoming 4000) ∧
    earlyDebt (exceptFor accel) early 18 = .ok none ∧ earlyDebt (exceptFor accel) early 20 = .ok (duty r.incoming 4000) ∧
    earlyDebt whole {early with delivery := .unproved} 18 = .error .delivery ∧
    earlyDebt whole {early with trigger := none} 18 = .ok none ∧
    earlyDebt whole {early with recipient := r.original} 18 = .ok none ∧
    earlyDebt (exceptFor accel) oldCall 15 = .ok (duty r.incoming 4000) := by
  repeat' first | apply And.intro | rfl

private def currency := sub.debt.claim.item
private def wire (key who : String) (day amt : Nat) (capacity : Capacity String String := .principal) :
    ClaimTransfer.Entry String (Posting String String String) :=
  ⟨r.debt,key,t day,.external ⟨who,r.creditor,currency,amt,capacity⟩⟩
private def interest : InterestPeriod String String := {
  ref := r,id := "проценты за период",fromExclusive := 14,through := 19,fixing := 18,
  regime := .revised (some .agreement),calendar := fun _ => ⟨.common,none,none,some 3650⟩,
  exercise := {maturity := .fixed ⟨20,20,by decide⟩}}
private def interestWire : ClaimTransfer.Entry String (Posting String String String) :=
  ⟨r.debt,"оплата процентов",t 21,.interestPaid interest.id r.incoming r.creditor currency 3⟩
private def paid : F := {sub with journal := [wire "капитал" r.incoming 17 1000,interestWire]}
private def interestDue (f : F) (rights : Rights String String) (day : Nat) :=
  (f.interestPosition rights interest (t day) (t 25) (fun _ n => n)).map (fun a => (a.accrued,a.paid,a.againstIncoming))
example :
    interestDue paid whole 19 = .ok (17,0,none) ∧ interestDue paid whole 20 = .ok (17,0,duty r.incoming 17) ∧
    interestDue paid whole 21 = .ok (17,3,duty r.incoming 14) ∧
    interestDue paid (exceptFor (.interest interest.id)) 21 = .ok (17,3,none) ∧
    (paid.incomingPrincipal whole none (t 21) (t 25) (fun _ n => n)) = .ok (duty r.incoming 3000) ∧
    interestDue {paid with journal := paid.journal ++ paid.journal} whole 21 = interestDue paid whole 21 := by
  repeat' first | apply And.intro | rfl

private def other := "компания-поручитель"
private def surety : SecurityFile String String := {
  ref := r,id := "поручительство",provider := other,asset := none,
  instrument := ⟨r.debt,.surety,true,none,false,true⟩,validFrom := t 5,
  suretyNotice := some ⟨15,19,by decide⟩}
private def named (c : SecurityFile String String) (time : Moment) : Permission String String :=
  ⟨c.id,r,c.provider,r.creditor,some [r.incoming],time,time,false⟩
private def approved := {surety with permissions := [named surety (t 18 14)]}
private def terms : Surety.Terms String String := {
  id := surety.id,debtor := r.original,creditor := r.creditor,surety := other,
  formation := .writtenAgreement,scope := .specified r.debt,effectiveFrom := 5,totalPaymentLimit := some 2500}
private def cover (f : F) (c : SecurityFile String String) (day : Nat) := f.securityAt c (t day) (t 25)
private def claim (f : F) (c : SecurityFile String String) (day : Nat) := f.thirdSurety c terms 0 (t day) (t 25)
private def afterPayment := {sub with journal := [wire "поручитель уплатил" other 21 700 (.priorSurety surety.id r.incoming)]}
private def pledged : SecurityFile String String := {
  ref := r,id := "залог",provider := r.original,asset := some "автомобиль А",
  instrument := ⟨r.debt,.pledge,true,some 3500,false,true⟩,validFrom := t 6}
private def transfer : AssetMove String String := ⟨r,"автомобиль А",r.original,r.incoming,t 14 10,t 14 10⟩
private def moved := {pledged with moves := [transfer]}
private def signed := {pledged with permissions := [{named pledged (t 13) with agreedWithCreditor := true}]}
example :
    cover sub surety 13 = .ok ⟨.original,other,4000⟩ ∧ cover sub surety 18 = .ok ⟨.awaitingSurety,other,0⟩ ∧
    cover sub surety 20 = .ok ⟨.ended,other,0⟩ ∧ cover sub approved 18 = .ok ⟨.incoming,other,4000⟩ ∧
    cover sub {surety with permissions := [named surety (t 20)]} 21 = .ok ⟨.ended,other,0⟩ ∧
    cover sub {surety with permissions := [{named surety (t 10) with debtors := none}]} 21 = .ok ⟨.ended,other,0⟩ ∧
    cover joint surety 21 = .ok ⟨.original,other,4000⟩ ∧ claim sub approved 20 = .ok none ∧
    claim sub approved 21 = .ok (duty other 2500) ∧ claim afterPayment approved 22 = .ok (duty other 1800) ∧
    claim {afterPayment with journal := afterPayment.journal ++ afterPayment.journal} approved 22 = .ok (duty other 1800) ∧
    (afterPayment.incomingPrincipal whole none (t 22) (t 25) (fun _ n => n)) = .ok (duty r.incoming 3300) ∧
    cover sub {surety with instrument := {surety.instrument with method := .independentGuarantee}} 21 = .ok ⟨.independentTerms,other,0⟩ := by
  repeat' first | apply And.intro | rfl

example :
    cover sub pledged 21 = .ok ⟨.ended,r.original,0⟩ ∧ cover sub signed 21 = .ok ⟨.incoming,r.original,3500⟩ ∧
    cover sub moved 21 = .ok ⟨.incoming,r.incoming,3500⟩ ∧ cover joint pledged 21 = .ok ⟨.original,r.original,3500⟩ ∧
    cover sub {pledged with moves := [{transfer with property := "автомобиль Б"}]} 21 = .ok ⟨.ended,r.original,0⟩ ∧
    cover sub {pledged with moves := [{transfer with passed := t 15,known := t 15}]} 21 = .ok ⟨.ended,r.original,0⟩ ∧
    cover sub {pledged with permissions := [named pledged (t 13)]} 21 = .ok ⟨.ended,r.original,0⟩ ∧
    cover paid moved 21 = .ok ⟨.incoming,r.incoming,3000⟩ ∧
    paid.pledgeProceeds moved "автомобиль А" ⟨2900,400⟩ (t 21) (t 25) = .ok 2500 ∧
    paid.pledgeProceeds moved "автомобиль Б" ⟨2900,400⟩ (t 21) (t 25) = .error .scope := by
  repeat' first | apply And.intro | rfl

private def advance (c : SecurityFile String String) := {c with permissions := [named c (t 11)]}
private def thirdPledge := {pledged with provider := other}
private def refused := {sub with facts := {sub.facts with messages := [
  ⟨r,.declineRelease,r.original,r.creditor,t 14 10,.received (t 14 10),t 14 10⟩]}}
private def paidOff := {paid with journal := wire "остаток" r.incoming 20 3000 :: paid.journal}
example :
    interestDue paidOff whole 21 = .ok (17,3,duty r.incoming 14) ∧
    act paidOff whole note 21 = .ok (some {note.duty with debtor := r.incoming}) ∧
    cover refused surety 21 = .ok ⟨.original,other,4000⟩ ∧
    cover joint (advance surety) 21 = .ok ⟨.both,other,4000⟩ ∧
    cover sub (advance thirdPledge) 21 = .ok ⟨.ended,other,0⟩ ∧
    cover sub {thirdPledge with permissions := [{named thirdPledge (t 10) with agreedWithCreditor := true}]} 21 =
      .ok ⟨.incoming,other,3500⟩ ∧
    sub.securityAt {pledged with moves := [{transfer with known := t 23}]} (t 20) (t 21) = .error .evidence ∧
    claim {joint with journal := afterPayment.journal} surety 22 = .error .wrongReceipt ∧
    claim {joint with journal := [wire "уплатил за дилера" other 21 700 (.priorSurety surety.id r.original)]} surety 22 =
      .ok (duty other 1800) := by repeat' first | apply And.intro | rfl

end Obligations.AssumedRightsExamples
