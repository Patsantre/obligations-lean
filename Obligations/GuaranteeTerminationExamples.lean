import Obligations.GuaranteeTermination
import Obligations.GuaranteePresentationExamples

namespace Obligations.GuaranteeTerminationExamples
open IndependentGuarantee Variation Termination
open GuaranteePresentationExamples (file policy claim assigned)

private def t (day hour : Nat) : Moment := ⟨day,hour⟩
private def bank (who : String) (n : Nat) := Money.paymentDuty "банк" who (Transfer.mk (.money "RUB")) n
private def early := {claim with main := {claim.main with sent := t 8 9, delivery := .received (t 9 10)}}
private def base := file policy early
private def asFile (f : File String String) (acts : List (Delivered String String)) :=
  {f with events := f.events ++ acts}
private def view (f : File String String) (day hour : Nat) :=
  (inspect f (t day hour)).map (fun r => (r.newDemands,r.first,r.documentBack,r.pending.length))
private def due (f : File String String) (day hour : Nat) (id := "Т") := f.claimFiling id (t day hour)
private def fact (b : Release.Basis) (day hour : Nat) : Fact := ⟨.statutory b,.exact (t day hour)⟩
private def note (sender target : String) (day : Nat) (text := "условия") : Release.Statement String String :=
  ⟨"Г",text,sender,target,t day 8,true,true⟩
private def cleared : Release.Scope String := {priorLiability := .released}
private def kept : Release.Scope String := {priorLiability := .retained}
private def stop (day : Nat) (scope := kept) (who := "покупатель") : Delivered String String :=
  ⟨t day 10,.ending (.waiver (note who "банк" day) scope)⟩
private def handBack (day : Nat) (item := Release.ReturnedItem.issuedInstrument) (who := "покупатель")
    (bound : Option Bool := none) : Delivered String String :=
  ⟨t day 12,.ending (.returned ⟨"Г","банк",who,item,bound⟩)⟩
private def contract (day : Nat) : Release.Agreement String String :=
  ⟨note "банк" "покупатель" day,t day 10,note "покупатель" "банк" (day+1)⟩
private def requiresOriginal := {base with original := {base.original with returnRequired := true}}
private def accord (day : Nat) (scope := kept) (rule : Option Bool := none) : Delivered String String :=
  ⟨t (day+1) 12,.ending (.agreement (contract day) scope rule)⟩

example :
    let exp := fact .expired 21 0
    let mailed := file policy
    view mailed 20 23 = .ok (.accepting,[],false,0) ∧
    view mailed 21 0 = .ok (.closed,[exp],false,0) ∧
    due mailed 21 0 = .ok none ∧
    (position mailed "Т" (t 23 10)).map (fun r => (r.guarantee.newDemands,r.presentation,r.outstanding)) =
      .ok (.closed,.complete (t 20 17) (t 23 10),bank "покупатель" 100000) ∧
    due (file {policy with deadline := .receipt}) 23 10 = .ok none ∧
    view (asFile requiresOriginal [handBack 21]) 25 10 = .ok (.closed,[exp],true,0) ∧
    view {base with caseData := {base.caseData with calendar := ⟨[20,21]⟩}} 22 23 = .ok (.accepting,[],false,0) := by
  repeat' first | apply And.intro | rfl

private def paidWith (amount final : Nat) :=
  let rows : List (Receipt String String) := [
    ⟨"Г","Т","банк","покупатель",.money "RUB",12,final⟩,⟨"Г","Т","банк","покупатель",.money "RUB",12,amount⟩]
  {requiresOriginal with caseData := {requiresOriginal.caseData with
    receipts := rows
    paymentOrder := fun r => some (if r.quantity = amount then 10 else 15)}}

example :
    let f := paidWith 40000 60000
    view f 12 14 = .ok (.accepting,[],false,0) ∧ due f 12 14 = .ok (bank "покупатель" 60000) ∧
    view f 12 15 = .ok (.closed,[fact .paid 12 15],false,0) ∧ due f 12 15 = .ok none ∧
    view (asFile f [handBack 14]) 15 9 = .ok (.closed,[fact .paid 12 15],true,0) ∧
    view (paidWith 40000 59000) 15 9 = .ok (.accepting,[],false,0) ∧
    view {f with caseData := {f.caseData with paymentOrder := fun _ => none}} 13 10 =
      .ok (.closed,[⟨.statutory .paid,⟨12,none⟩⟩],false,0) := by
  repeat' first | apply And.intro | rfl

example :
    let signed := asFile requiresOriginal [stop 10,handBack 11 .copyOnly,handBack 12]
    view (asFile base [stop 10]) 10 10 = .ok (.closed,[fact .waiver 10 10],false,0) ∧
    due (asFile base [stop 10]) 11 9 = .ok none ∧
    view signed 11 15 = .ok (.accepting,[],false,1) ∧ due signed 11 15 = .ok (bank "покупатель" 100000) ∧
    view signed 12 12 = .ok (.closed,[fact .waiver 12 12],true,0) ∧ due signed 12 12 = .ok none ∧
    view (asFile requiresOriginal [handBack 10]) 12 8 = .ok (.accepting,[],true,0) ∧
    view (asFile requiresOriginal [handBack 9,stop 10]) 10 12 = .ok (.closed,[fact .waiver 10 10],true,0) ∧
    view (asFile base [stop 10 kept "поставщик"]) 12 12 = .ok (.accepting,[],false,0) := by
  repeat' first | apply And.intro | rfl

example :
    let noAcceptance := {(contract 10) with acceptance := note "покупатель" "банк" 11 "иная редакция"}
    let replacement := {(contract 10) with offer := note "поставщик" "покупатель" 10}
    let change := fun agreement => (⟨t 11 12,.ending (.agreement agreement kept none)⟩ : Delivered String String)
    view (asFile base [accord 10]) 11 12 = .ok (.closed,[fact .agreement 11 12],false,0) ∧
    view (asFile requiresOriginal [accord 10 kept (some false)]) 11 12 = .ok (.closed,[fact .agreement 11 12],false,0) ∧
    view (asFile base [accord 10 kept (some true)]) 11 12 = .ok (.accepting,[],false,1) ∧
    view (asFile base [change noAcceptance,handBack 12]) 12 13 = .ok (.accepting,[],true,0) ∧
    view (asFile base [change replacement]) 11 13 = .ok (.accepting,[],false,0) ∧
    view (asFile requiresOriginal [stop 9,⟨t 11 12,.ending (.returnClause (contract 10) false true)⟩]) 12 10 =
      .ok (.closed,[fact .waiver 11 12],false,0) := by repeat' first | apply And.intro | rfl

example :
    let again := {early with main := {early.main with demand := "Т2", sent := t 12 9, delivery := .received (t 13 10)}}
    let records := {base with caseData := {base.caseData with filings := some [early,again]}}
    let preserved := asFile records [stop 10 {kept with savedDemands := ["Т","Т2"]}]
    view preserved 14 9 = .ok (.closed,[fact .waiver 10 10],false,0) ∧
    due preserved 14 9 = .ok (bank "покупатель" 100000) ∧ due preserved 14 9 "Т2" = .ok none ∧
    due (asFile assigned [stop 23 kept "покупатель"]) 26 9 = .ok (bank "фонд" 70000) ∧
    due (asFile assigned [stop 25 kept "фонд"]) 26 9 = .ok none := by repeat' first | apply And.intro | rfl

private def known (basis : Option Release.Basis) (day hour : Nat) : Knowledge String String :=
  ⟨"Г","банк",basis,t day hour,none⟩
private def tell (who : String) (day sent got : Nat) : Termination.Notice String String :=
  ⟨"Г","банк",who,t day sent,some (t day got),true,none⟩
private def service (f : File String String) (day : Nat) (k : List (Knowledge String String))
    (messages : List (Termination.Notice String String)) (last : Option Moment := none) := do
  let r ← inspect f (t day 20)
  let n ← r.notice k messages last
  return match n with
    | .due d start got timing => (3,some d.creditor,some start,got,some timing)
    | .knowledgeUnproved => (1,none,none,none,none)
    | .basisUncertain => (2,none,none,none,none)
    | .noStatutoryEvent => (0,none,none,none,none)

example :
    let k := [known (some .expired) 21 9]
    service base 19 k [] = .ok (0,none,none,none,none) ∧
    service base 22 [known (some .waiver) 21 9] [] = .ok (1,none,none,none,none) ∧
    service base 22 k [tell "покупатель" 21 11 12] = .ok (3,some "поставщик",some (t 21 9),none,some .needsFacts) ∧
    service base 22 k [tell "поставщик" 21 10 11] (some (t 21 12)) =
      .ok (3,some "поставщик",some (t 21 9),some (t 21 11),some .timely) ∧
    service base 22 k [tell "поставщик" 21 10 13] (some (t 21 12)) =
      .ok (3,some "поставщик",some (t 21 9),some (t 21 13),some .late) := by repeat' first | apply And.intro | rfl

private def fund := {assigned with caseData := {assigned.caseData with paymentOrder := fun _ => some 10}}
private def proc : GuaranteeResponse.Proceedings String String := {guarantee := "Г",demand := "Т"}
private def rates : GuarantorLiability.Interest := {calendar := fun _ => ⟨.common,none,some 3650,none⟩}
private def evidence : GuarantorLiability.Evidence String String := {guarantee := "Г",demand := "Т",cash := "RUB"}
private def balance (f : File String String) (day : Nat) (e := evidence) :=
  (GuarantorLiability.assess f proc e rates (t day 18)).map (fun a => (a.performance,a.additional))

example :
    let transfer := (⟨"Г","Т","банк","фонд",.money "RUB",31,70000⟩ : Receipt String String)
    let paid := {fund with caseData := {fund.caseData with receipts := fund.caseData.receipts ++ [transfer]}}
    let morning := fun scope => asFile fund [⟨t 31 0,.ending (.waiver (note "фонд" "банк" 30) scope)⟩]
    let ambiguous : Release.Scope String := {}
    balance paid 32 = .ok (none,bank "фонд" 210) ∧
    ((inspect paid (t 32 18)).map (fun r => r.events.contains (fact .paid 31 10))) = .ok true ∧
    balance (morning kept) 32 = .ok (none,bank "фонд" 140) ∧
    balance (morning cleared) 30 = .ok (bank "фонд" 70000,bank "фонд" 140) ∧
    balance (morning cleared) 32 = .ok (none,none) ∧
    balance (morning ambiguous) 32 = .error (.file (.release .accruedScope)) ∧
    balance (asFile fund [stop 31 kept "фонд"]) 32 = .error .paymentTime ∧
    balance (asFile fund [stop 31 kept "фонд"]) 32 {evidence with timing := {extinctionDayBase := fun _ => some 30000}} =
      .ok (none,bank "фонд" 170) := by repeat' first | apply And.intro | rfl

example :
    let f := asFile base [stop 10]
    let payment : Receipt String String := ⟨"Г","Т","банк","покупатель",.money "RUB",11,100000⟩
    let paid := {f with caseData := {f.caseData with receipts := [payment], paymentOrder := fun _ => some 12}}
    let mandate : Recourse String String := {demands := [⟨early.demandAt (t 8 9),9⟩]}
    let authorized := {mandate with permissions := [⟨"Г","Т","банк","поставщик",t 11 12,t 12 9,100000⟩]}
    view paid 13 9 = .ok (.closed,[fact .waiver 10 10],false,0) ∧
    (paid.principalPaid (t 13 9)) = .ok 0 ∧
    ((paid.recovery mandate (t 13 9)).map fun r => (r.regular,r.bySeparatePermission)) = .ok (0,0) ∧
    ((paid.recovery authorized (t 13 9)).map fun r => (r.regular,r.bySeparatePermission)) = .ok (0,100000) := by
  repeat' first | apply And.intro | rfl

example :
    let waiting := {assigned with original := {assigned.original with returnRequired := true}}
    let returns := fun bound => {waiting with events := [stop 18] ++ assigned.events ++ [handBack 23 .issuedInstrument "фонд" bound]}
    let specific := {policy with lastOrdinal := some 15}
    view (file specific) 20 15 = .ok (.accepting,[],false,0) ∧
    view (file specific) 20 16 = .ok (.pastFilingHour,[],false,0) ∧
    due (returns (some false)) 26 12 = .ok (bank "фонд" 70000) ∧
    due (returns (some true)) 26 12 = .ok none ∧
    due (returns none) 26 12 = .error (.release .holderInTransit) := by repeat' first | apply And.intro | rfl

example :
    let f := paidWith 40000 60000
    let daysOnly := {f with caseData := {f.caseData with paymentOrder := fun _ => none}}
    let k := known (some .paid) 12 18
    let earlyNotice := tell "поставщик" 11 8 9
    let missing := {(tell "поставщик" 12 19 20) with delivered := none}
    let other := {(tell "поставщик" 12 19 20) with statesTermination := false}
    service daysOnly 13 [k] [] = .ok (2,none,none,none,none) ∧
    service daysOnly 13 [{k with afterEvent := some true}] [earlyNotice,missing,other] (some (t 12 21)) =
      .ok (3,some "поставщик",some (t 12 18),none,some .late) ∧
    service daysOnly 13 [{k with afterEvent := some true}] [tell "поставщик" 12 19 20] (some (t 12 21)) =
      .ok (3,some "поставщик",some (t 12 18),some (t 12 20),some .timely) ∧
    view {base with original := {base.original with validity := some ⟨.dated 24,.dated 20⟩}} 25 9 =
      .ok (.noEffectiveWindow,[],false,0) := by repeat' first | apply And.intro | rfl

example :
    let shares := Subject.shares "выпуск А"
    let r : Receipt String String := ⟨"Г","Т","банк","покупатель",shares,12,80⟩
    let sub := {early with subject := shares,requested := 80}
    let paper := file policy sub
    let f := {paper with
      original := {paper.original with subject := shares,quantity := some (.fixed 80),returnRequired := true}
      caseData := {paper.caseData with ordinaryNoncashRules := true,receipts := [r],paymentOrder := fun _ => some 10}}
    let fromBuyer := (⟨note "покупатель" "банк" 10,t 10 10,note "банк" "покупатель" 11⟩ : Release.Agreement String String)
    view f 12 11 = .ok (.closed,[fact .paid 12 10],false,0) ∧
    view {f with caseData := {f.caseData with ordinaryNoncashRules := false}} 12 11 =
      .error (.source .performanceNeedsAdaptation) ∧
    view (asFile base [⟨t 11 12,.ending (.agreement fromBuyer kept none)⟩]) 12 9 =
      .ok (.closed,[fact .agreement 11 12],false,0) ∧
    view (asFile requiresOriginal [stop 9,⟨t 11 12,.ending (.returnClause (contract 10) false false)⟩]) 12 9 =
      .ok (.accepting,[],false,1) := by repeat' first | apply And.intro | rfl

example :
    let pause : GuaranteeResponse.Hold String := {
      start := t 25 11, duration := .days 7
      grounds := [⟨.other "просьба поставщика",some (t 24 9),some true⟩]}
    let stopped := {proc with hold := some pause}
    let loss : GuaranteeResponse.Loss String := ⟨"фонд",t 29 10,t 30 9,some true,some 1000⟩
    let supplier := {loss with claimant := "поставщик", amount := some 300}
    let payment : GuaranteeResponse.Credit String String := ⟨"расход","фонд",t 30 11,200⟩
    let book : GuaranteeResponse.LossBook String String := {
      guarantee := "Г", demand := "Т", losses := [("расход",loss),("расход принципала",supplier)], receipts := [("возмещение",payment)]}
    let f := asFile fund [stop 31 cleared "фонд"]
    let awards := fun day => (GuaranteeResponse.damages f stopped book (t day 18)).map
      (fun xs => xs.map fun x => (x.creditor, match x.content with | .perform a => a.quantity | _ => 0))
    awards 30 = .ok [("поставщик",300),("фонд",800)] ∧ awards 31 = .ok [("поставщик",300)] := by
  exact ⟨rfl,rfl⟩

end Obligations.GuaranteeTerminationExamples
