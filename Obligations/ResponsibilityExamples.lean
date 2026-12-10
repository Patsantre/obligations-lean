import Obligations.Responsibility
import Obligations.DamageExamples
import Obligations.SecurityExamples

namespace Obligations.ResponsibilityExamples
open Responsibility Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def found (b : Bool) (day := 24) : Evidence := .decided b (t day)
private def building := DamageExamples.constructionLosses
private def r := building.ref
private def file (facts : Facts String) (close := some (t 28)) : Case String String :=
  ⟨r,fun _ => facts,close⟩
private def ordinary : Facts String := {wrongful := found true,inBusiness := found false}
private def entrepreneur := {ordinary with inBusiness := found true}
private def diligent : Care := ⟨found true,found true⟩
private def privateCare := {ordinary with care := diligent}
private def businessCare := {entrepreneur with care := diligent}
private def total (f : Facts String) (asOf := t 30) (losses := building) :=
  ((file f).workAward ContractTransferExamples.construction losses (t 25) asOf Prod.mk).map (·.damages)
private def decide (f : Facts String) (asOf := t 30) := (file f).decide r.occurred asOf
private def road (cause := Cause.externalEvent) : Hindrance String :=
  ⟨"перекрытие единственного пути",cause,t 20,some (t 23),found true,found true,found true,found true⟩
private def storm (f : Facts String) := {f with obstacles := [road]}
example :
    decide {ordinary with wrongful := found false} = .lawful ∧
    total {ordinary with wrongful := found false} = .ok 0 ∧
    decide ordinary (t 25) = .pending ∧ total ordinary (t 25) = .error (.damages .liabilityEvidence) ∧
    decide ordinary = .faultNotRebutted ∧ total ordinary = .ok 1900 ∧
    decide privateCare = .noFault ∧ total privateCare = .ok 0 ∧
    decide {ordinary with care := ⟨found true,.pending⟩} = .faultNotRebutted ∧
    decide {ordinary with care := ⟨found true,found true 29⟩} = .faultNotRebutted ∧
    decide businessCare = .businessRisk ∧ total businessCare = .ok 1900 ∧
    decide (storm entrepreneur) = .forceMajeure ∧ total (storm entrepreneur) = .ok 0 ∧
    decide {entrepreneur with obstacles := [road .supplierDefault,{road .marketShortage with id := "рынок"},
      {road .noFunds with id := "средства"}]} = .businessRisk ∧
    decide {entrepreneur with obstacles := [road,road]} = .forceMajeure ∧
    decide {entrepreneur with obstacles := [road,{road with extraordinary := found false}]} = .conflicting ∧
    decide {entrepreneur with obstacles := [{road with madePerformanceImpossible := found false}]} = .businessRisk ∧
    decide {entrepreneur with obstacles := [{road with extraordinary := .pending},
      {road with id := "другой маршрут",unavoidableForPeers := found false}]} = .businessRisk ∧
    (file (storm entrepreneur)).decide (t 23) (t 30) = .businessRisk ∧
    decide {entrepreneur with obstacles := [road],grade := some (t 24,.intentional)} = .conflicting ∧
    decide {ordinary with inBusiness := .pending} = .liableUnderEitherRule := by
  repeat' first | apply And.intro | rfl

private def lateStorage (g : Grade) (due : Moment) := {ordinary with
  basis := storageBasis "п. 2 ст. 901" due r.occurred true .general,grade := some (t 24,g)}
private def relaxed := {businessCare with basis := .agreement "условие о вине" (t 5) (found true) .fault}
example :
    decide (lateStorage .ordinaryNegligence (t 18)) = .belowThreshold ∧
    decide (lateStorage .grossNegligence (t 18)) = .culpable ∧
    decide (lateStorage .intentional (t 18)) = .culpable ∧
    decide (lateStorage .ordinaryNegligence (t 23)) = .culpable ∧
    decide relaxed = .noFault ∧ total relaxed = .ok 0 ∧
    decide {relaxed with basis := .agreement "позднейшее изменение" (t 22) (found true) .fault} = .businessRisk := by
  repeat' first | apply And.intro | rfl

private def cap : CapClause String := {
  id := "ограничение убытков",agreed := t 10,cap := 600,adhesion := found false,consumerCreditor := found false,
  intentionalBreach := .pending,otherBar := found false}
private def capped (c := cap) := {building with limitTerms := some ⟨r,none,some c⟩}
private def status (f : Facts String) (asOf := t 30) :=
  ((file f).fileAt (capped cap) asOf).map (fun x => x.limitTerms.map (fun ts => ts.clauseStatus (t 25) asOf))
example :
    status entrepreneur (t 25) = .ok (some (.unresolved .intentEvidence)) ∧
    status entrepreneur = .ok (some .absenceNotProved) ∧ total entrepreneur (t 30) (capped cap) = .ok 1900 ∧
    status {entrepreneur with noIntent := found true} = .ok (some .applies) ∧
    total {entrepreneur with noIntent := found true} (t 30) (capped cap) = .ok 600 ∧
    status {entrepreneur with grade := some (t 24,.intentional)} = .ok (some .void401) ∧
    total {entrepreneur with grade := some (t 24,.intentional)} (t 30) (capped {cap with cap := 0}) = .ok 1900 ∧
    total {entrepreneur with grade := some (t 24,.intentional)} (t 30) (capped {cap with agreed := t 23}) = .ok 600 ∧
    total entrepreneur (t 30) {building with limit := .inAdvance 600 (found false)} = .ok 1900 := by
  repeat' first | apply And.intro | rfl

-- По тому же займу из главы 3 проверяются начисление и непогашенный остаток.
private def loan := SecurityExamples.loan
private def lr : Ref Nat String := ⟨1,loan.id,2,loan.debtor,loan.creditor,t 11 0⟩
private def bank (business : Bool) : Case Nat String := ⟨lr,fun d =>
  {wrongful := found true 15,inBusiness := found business 1,
   care := if d.day == 12 || d.day == 13 then ⟨found true 15,found true 15⟩ else {}},some (t 18)⟩
private def fine : Penalty.Clause Nat := {
  debtId := loan.id,form := .signedDocument,agreedForThisBreach := true,tariff := {dailyBps := 10}}
private def accrued (business : Bool) :=
  ((bank business).incident lr (Penalty.installmentDelay loan (fun _ => .unknown)) (t 20)).map
    (fun i => (i.accrued none (some fine) ⟨11,some 14⟩ 14).map (fun p => p.map (·.amount)))
example :
    accrued false = .ok (.ok (some 600)) ∧ accrued true = .ok (.ok (some 1200)) ∧
    (loan.position 14).due = 150000 ∧
    ((bank false).incident {lr with episode := 3} (Penalty.installmentDelay loan (fun _ => .liable)) (t 20)).toOption.isNone = true := by
  repeat' first | apply And.intro | rfl

end Obligations.ResponsibilityExamples
