import Obligations.MonetaryRecovery
import Obligations.DefaultInterestExamples

namespace Obligations.MonetaryRecoveryExamples
open Damages Damages.DefaultInterest
open Surety (Moment)
open DefaultInterestExamples (historicSupply supplyLosses)

private def d (day : Nat) : Moment := ⟨day,24⟩
private def a := historicSupply
private def f := supplyLosses
private def first := a.ref.occurred.day
private def last := first+3
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (d day)
private def clause : Penalty.Clause String :=
  {debtId := a.ref.duty,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := 10000}}
private def penalty : PenaltyTerms String String := {clause := some clause}
private def arrange (mode : Mode) : Arrangement String String := ⟨a.ref,.agreement "санкции за просрочку",mode,yes (first-1)⟩
private def both := {penalty with relation := some (arrange .together)}
private def alternative := {penalty with relation := some (arrange .choice)}
private def election (s : Sanction) (day : Nat) : PenaltyRecovery.Election String String Sanction :=
  ⟨a.ref,a.ref.creditor,s,d day,yes day⟩
private def withVotes (es : List (PenaltyRecovery.Election String String Sanction)) :=
  {alternative with choices := some ⟨d (last+5),es⟩}
private def paid (credit : Credit String) (id : String) (amount : Nat) : Receipt String String :=
  ⟨a.ref,id,a.currency,d last,d last,credit,amount⟩
private def calculate (terms := penalty) (account := a) (file := f) (pricing : Pricing String String := {}) :=
  account.recovery file terms pricing (d last) (d (last+3))
private def sums (i p loss : Nat) : Branch (Balance String) := ⟨.ok i,.payable (.ok p) (.ok loss)⟩
private def result (i p loss : Nat) : Except (DefaultInterest.Issue String) (Recovery (Balance String)) :=
  .ok (.settled (sums i p loss))
private def withoutRates := {a with rates := {a.rates with deposits := fun _ _ _ => none,keyRate := fun _ => none}}
private def law : PenaltyTerms String String := {statute := some ⟨{fine := 10000},false⟩}
private def lossRule (kind : PenaltyRecovery.Kind) : PenaltyRecovery.Terms String String :=
  ⟨a.ref,.agreement "неустойка и убытки",kind,yes (first-1)⟩

example :
    calculate = result 0 10000 40000 ∧
    calculate penalty withoutRates = result 0 10000 40000 ∧
    calculate law = result 0 10000 40000 ∧
    calculate {law with lossRule := some (lossRule .cumulative)} = .error .penaltyTerms ∧
    calculate {penalty with clause := some {clause with form := .oral}} = result 30790 0 19210 ∧
    calculate {penalty with clause := some {clause with agreedForThisBreach := false}} = result 30790 0 19210 ∧
    calculate both = result 30790 10000 9210 ∧
    calculate {both with lossRule := some (lossRule .cumulative)} = result 30790 10000 19210 ∧
    calculate {both with lossRule := some (lossRule .exclusive)} = result 30790 10000 0 ∧
    calculate both a {f with limit := .byLaw 7000} = result 30790 10000 7000 ∧
    calculate {both with relation := some {arrange .together with applies := .pending}} = .error .penaltyTerms ∧
    calculate alternative = .ok (.choose (sums 0 10000 40000) (sums 30790 0 19210)) ∧
    calculate (withVotes [election .penalty last,election .interest first]) = result 30790 0 19210 ∧
    calculate (withVotes [election .interest last,election .penalty first]) = result 0 10000 40000 ∧
    calculate (withVotes [election .penalty first,election .interest first]) = .error (.damages .conflictingElections) := by
  repeat' first | apply And.intro | rfl

private def payments := {f with receipts := [paid .paidInterest395 "проценты" 10000,
  paid .paidPenalty "штраф" 3000,paid .paidDamages "убытки" 5000]}
example :
    calculate both a payments = result 20790 7000 4210 ∧
    calculate penalty a payments = .error (.damages .incompatibleCredit) ∧
    calculate alternative a {f with receipts := [paid .paidDamages "убытки" 5000]} =
      .ok (.choose (sums 0 10000 35000) (sums 30790 0 14210)) ∧
    calculate {both with lossRule := some (lossRule .alternative)} =
      .ok (.settled ⟨.ok 30790,.alternatives (.ok 10000) (.ok 19210)⟩) ∧
    calculate both withoutRates = .ok (.settled
      ⟨.error (.rate first),.payable (.ok 10000) (.error (.rate first))⟩) := by
  repeat' first | apply And.intro | rfl

private def contractual := {a with special := some (.agreement "12 % годовых",fun _ => some 1200)}
private def review (n : Nat) : InterestReview String String := {
  ref := a.ref,currency := a.currency,through := d last,known := d (last+2),
  onDebtorMotion := true,clearlyDisproportionate := true,awarded := n}
private def checked (r : InterestReview String String) : Pricing String String := {review := some r}
private def price (account := contractual) (j := review 35000) (known := last+3) :=
  (account.price f (checked j) (d last) (d known)).map (fun p => (p.accrued.amount,p.awarded))
example :
    price = .ok (42000,35000) ∧
    price contractual (review 30790) = .ok (42000,30790) ∧
    price contractual (review 30789) = .error (.belowFloor 30790) ∧
    price contractual (review 42001) = .error .invalidReduction ∧
    price contractual {review 35000 with onDebtorMotion := false} = .error .invalidReduction ∧
    price contractual {review 35000 with clearlyDisproportionate := false} = .error .invalidReduction ∧
    price a (review 20000) = .error .invalidReduction ∧
    price contractual (review 35000) last = .ok (42000,42000) ∧
    calculate both contractual f (checked (review 35000)) = result 35000 10000 5000 ∧
    calculate both contractual payments (checked (review 35000)) = result 25000 7000 0 := by
  repeat' first | apply And.intro | rfl

-- Учебная ставка даёт ровно 10 % в день, суммы выражены в копейках.
private def debt : Security.Installments String String :=
  ⟨"цена","покупатель","поставщик",0,10000,[⟨1,10000⟩],by decide,[⟨3,10000⟩]⟩
private def exampleRates : Rates String := {a.rates with
  depositsFrom := 0,keyFrom := 1,year := fun _ => .common,keyRate := fun _ => some 36500}
private def base := ofInstallments "сделка" "задержка денег" a.currency a.district debt 2 (d 12) exampleRates (fun _ => .liable)
private def high := {base with special := some (.agreement "учебная ставка",fun _ => some 365000),rounding := .agreedHalfUp}
private def losses : File String String := {ref := high.ref,market := f.market,completeThrough := d 12,heads := []}
private def daily : CompoundTerms String String := {
  ref := high.ref,basis := .agreement "ежедневно" (yes 1),applicable := yes 1,dueAtClose := fun _ => true,
  onOverdueInterest := fun _ => .liable}
private def compound (t : CompoundTerms String String) : Pricing String String := {compound := some t}
private def settledInterest (day : Nat) (p : Pricing String String) (file := losses) :=
  high.recovery file {} p (d day) (d 10)
private def interestPayment : Receipt String String := ⟨high.ref,"проценты",high.currency,d 2,d 2,.paidInterest395,600⟩
private def statute := {daily with basis := .statute "специальная норма"}
private def consumer := {daily with basis := .agreement "условие" (.decided false (d 1))}
example :
    settledInterest 2 (compound daily) = result 1000 0 0 ∧
    settledInterest 3 (compound daily) = result 2100 0 0 ∧
    settledInterest 4 (compound daily) = result 2310 0 0 ∧
    settledInterest 5 (compound daily) = result 2541 0 0 ∧
    settledInterest 5 {} = result 2000 0 0 ∧
    settledInterest 5 (compound consumer) = result 2000 0 0 ∧
    settledInterest 5 (compound statute) = result 2541 0 0 ∧
    settledInterest 5 (compound {daily with dueAtClose := fun day => day == 4}) = result 2200 0 0 ∧
    settledInterest 5 (compound {daily with onOverdueInterest := fun _ => .excused}) = result 2000 0 0 ∧
    settledInterest 4 (compound daily) {losses with receipts := [interestPayment,interestPayment]} = result 1584 0 0 ∧
    settledInterest 5 (compound {daily with basis := .agreement "условие" .pending}) =
      .ok (.settled ⟨.error .compoundEvidence,.payable (.ok 0) (.ok 0)⟩) := by
  repeat' first | apply And.intro | rfl

private def compoundReview : InterestReview String String :=
  {ref := high.ref,currency := high.currency,through := d 3,known := d 4,
   onDebtorMotion := true,clearlyDisproportionate := true,awarded := 1500,
   compoundFloor := some .principal,rebase := some ⟨4,600⟩}
private def compoundPrice (j := compoundReview) (day := 5) :=
  (high.price losses {compound := some daily,review := some j} (d day) (d 10)).map
    (fun p => (p.accrued.amount,p.awarded))
example :
    compoundPrice = .ok (2541,1815) ∧
    compoundPrice {compoundReview with rebase := some ⟨5,600⟩} = .ok (2541,1881) ∧
    compoundPrice {compoundReview with rebase := none} = .error .reviewEvidence ∧
    compoundPrice {compoundReview with rebase := some ⟨4,0⟩} = .error .invalidReduction ∧
    compoundPrice {compoundReview with compoundFloor := none} 3 = .error .reviewEvidence ∧
    compoundPrice {compoundReview with awarded := 200} 3 = .ok (2100,200) ∧
    compoundPrice {compoundReview with awarded := 200,compoundFloor := some .permittedCompound} 3 =
      .error (.belowFloor 201) ∧
    price contractual {review 30000 with through := d (last-1)} = .ok (42000,36000) := by
  repeat' first | apply And.intro | rfl

-- После первого погашения позднейшая задержка другого взноса не увеличивает
-- ни дневную неустойку, ни проценты в выписке по первому эпизоду.
private def twice : Security.Installments String String :=
  ⟨debt.id,debt.debtor,debt.creditor,0,20000,[⟨1,10000⟩,⟨4,10000⟩],by decide,[⟨2,10000⟩]⟩
private def early := {high with incident := Penalty.installmentDelay twice (fun _ => .liable)}
private def dailyPenalty : PenaltyTerms String String :=
  {clause := some {clause with debtId := early.ref.duty,tariff := {dailyBps := 100}},
   relation := some ⟨early.ref,.agreement "обе санкции",.together,yes 1⟩}
example :
    installmentStarts twice 7 = [2,5] ∧
    early.recovery losses dailyPenalty {} (d 7) (d 10) = result 1000 100 0 ∧
    early.recoveryDuties losses dailyPenalty {} (d 7) (d 10) Prod.mk =
      .ok (.settled ⟨.ok (some ⟨debt.debtor,debt.creditor,.perform (high.currency,1000)⟩),
        .payable (.ok (some ⟨debt.debtor,debt.creditor,.perform (high.currency,100)⟩)) (.ok none)⟩) := by
  repeat' first | apply And.intro | rfl

end Obligations.MonetaryRecoveryExamples
