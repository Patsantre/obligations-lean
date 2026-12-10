import Obligations.DefaultInterest

namespace Obligations.DefaultInterestExamples
open Damages Damages.DefaultInterest
open Surety (Moment)
open CurrencyClause (Nominal)
private def d (day : Nat) : Moment := ⟨day,24⟩
-- Порядковые номера григорианских дат, 1 января 1 г. имеет номер 1.
private def july29 := 736174
private def aug1 := 736177
private def rub := "копейка"
private def district := "ЦФО"
private def ledger : Security.Installments String String :=
  ⟨"цена","покупатель","поставщик",july29-1,36600000,[⟨july29,36600000⟩],by decide,
    [⟨aug1,18300000⟩,⟨aug1+1,18300000⟩]⟩
private def rates : Rates String := {
  depositsFrom := 735750,keyFrom := aug1,ruble := rub,year := fun _ => .leap,
  deposits := fun region currency day =>
    if region == district && currency == rub && july29 ≤ day && day < aug1 then some 752 else none,
  keyRate := fun day => if day == aug1 || day == aug1+1 then some 1050 else none}
def historicSupply := ofInstallments "поставка" "просрочка цены" rub district ledger (july29+1)
  (d (aug1+10)) rates (fun _ => .liable)
def supplyLosses : File String String := {
  ref := historicSupply.ref,market := {place := "Москва",currency := rub},completeThrough := d (aug1+10),
  heads := [⟨"потери",d aug1,.decided true (d (aug1+1)),.actual (.established 50000 (d (aug1+1)))⟩]}
private abbrev f := supplyLosses
private def report (a := historicSupply) (file := f) (day := aug1+2) :=
  (a.claims file (d day) (d (aug1+5))).map (fun c => (c.accrued.amount,c.interest,c.damages))
private def totals (p i l : Nat) : Except (DefaultInterest.Issue String)
    (Nat × Except (DefaultInterest.Issue String) Nat × Except (DefaultInterest.Issue String) Nat) :=
  .ok (p,.ok i,.ok l)
private def receipt (what : Credit String) (id : String) (n : Nat) : Receipt String String :=
  ⟨f.ref,id,rub,d (aug1+1),d (aug1+1),what,n⟩
private def paid := {f with receipts := [receipt .paidInterest395 "проценты" 10000,receipt .paidDamages "убытки" 5000]}

example :
    report historicSupply f july29 = totals 0 0 0 ∧
    report historicSupply f (july29+1) = totals 7520 7520 0 ∧
    report historicSupply f (aug1-1) = totals 15040 15040 0 ∧
    report historicSupply f aug1 = totals 25540 25540 24460 ∧
    report = totals 30790 30790 19210 ∧
    report historicSupply paid = totals 30790 20790 14210 ∧
    report historicSupply {paid with receipts := paid.receipts ++ paid.receipts} = totals 30790 20790 14210 ∧
    (ledger.position (aug1+1)).balance = 0 ∧
    (historicSupply.accrued (d (aug1+5)) (d (aug1+5))).map Accrued.lastCharged = .ok (some (aug1+1)) := by
  repeat' first | apply And.intro | rfl

private def particular := {historicSupply with special := some (.agreement "12 процентов",fun _ => some 1200)}
private def excuse (all : Bool) := {historicSupply with incident := {historicSupply.incident with
  responsibleOn := fun day => if all || day < aug1 then .excused else .liable}}
private def noProfit := {f with heads := [⟨"потери",d aug1,.decided true (d aug1),.estimatedProfit (.judicial none)⟩]}
example :
    report particular = totals 42000 42000 8000 ∧
    report {historicSupply with shorterThrough := some (aug1-1)} = totals 15040 15040 34960 ∧
    report (excuse true) = totals 0 0 0 ∧
    report (excuse false) = totals 15750 15750 34250 ∧
    report {historicSupply with district := "иной округ"} = .error (.rate (july29+1)) ∧
    report {historicSupply with rates := {rates with keyRate := fun _ => none}} = .error (.rate aug1) ∧
    report historicSupply noProfit = .ok (30790,.ok 30790,.error (.damages (.estimateRequired "потери"))) ∧
    report historicSupply {f with receipts := [receipt .paidInterest395 "повтор" 100,receipt .paidInterest395 "повтор" 200]} =
      .ok (30790,.error (.damages (.conflictingEntry "повтор")),.ok 19210) ∧
    (particular.accrued (d (aug1+2)) (d (aug1+2)) true).map Accrued.amount = .ok 30790 := by
  repeat' first | apply And.intro | rfl

-- Повторная просрочка отдельного взноса образует собственный эпизод.
private def two : Security.Installments String String :=
  ⟨ledger.id,ledger.debtor,ledger.creditor,1,2000,[⟨5,1000⟩,⟨10,1000⟩],by decide,[⟨6,1000⟩]⟩
private def sampleRates : Rates String := {rates with
  depositsFrom := 0,keyFrom := 1,year := fun _ => .common,keyRate := fun _ => some 3650}
private def sample (day : Nat) := ofInstallments "поставка" "взнос" rub district two day (d 15) sampleRates (fun _ => .liable)
example :
    installmentStarts two 14 = [6,11] ∧
    installmentStarts ledger (aug1+5) = [july29+1] ∧
    installmentStarts {two with payments := two.schedule} 15 = [] ∧
    ((sample 6).accrued (d 14) (d 15)).map Accrued.amount = .ok 1 ∧
    ((sample 11).accrued (d 14) (d 15)).map Accrued.amount = .ok 4 ∧
    ((sample 12).accrued (d 14) (d 15)).map Accrued.amount = .error .scope := by
  repeat' first | apply And.intro | rfl

-- После погашения цены обе оставшиеся обязанности адресованы исходному поставщику.
example : (historicSupply.claims paid (d (aug1+2)) (d (aug1+5))).map (fun c => c.duties Prod.mk) =
    .ok (.ok (some ⟨ledger.debtor,ledger.creditor,.perform (rub,20790)⟩),
         .ok (some ⟨ledger.debtor,ledger.creditor,.perform (rub,14210)⟩)) := by rfl

end Obligations.DefaultInterestExamples
