import Obligations.AssignmentForm

namespace Obligations.AssignmentFormExamples
open ClaimTransfer ClaimTransfer.Formality
open Surety (Moment)
private abbrev F := File String String String
private abbrev Facts := FileFacts String String
private def t (day : Nat) (hour := 18) : Moment := ⟨day,hour⟩
private def owner := "арендодатель"
private def fund := "фонд"
private def tenant := "арендатор"
private def lease := "договор аренды"
private def rent := "плата за февраль"
private def sale : Proposal String String := {
  id := "уступка арендной платы",move := ⟨rent,tenant,owner,fund,t 6 9⟩,route := .agreement true true}
private def ref : Reference String String := ⟨lease,sale.id,owner,fund,some [rent]⟩
private def book : F := {
  claim := ⟨rent,tenant,owner,"RUB",10000,true,.ordinary⟩,opening := t 1,completeThrough := t 25,proposal := sale}
private def paper (medium : Medium) : Instrument String String := ⟨ref,t 5,t 5,medium⟩
private def facts : Facts := {
  source := lease,originalForm := some .written,originalRegistry := some "ЕГРН",agreed := t 5,completeThrough := t 25
  instruments := [paper (.paper true)],formSettledOn := some (t 5)}
private def oral := {facts with instruments := [paper .oral],otherProof := .witnessesAlone}
private def notarized := {facts with originalForm := some .notarial}
private def review (f : Facts) (day := 8) := (f.review lease sale (t day)).map (fun r => (r.minimum,r.observed,r.status,r.witnessesRestricted))
private def payment (id payee : String) (day amount : Nat) (own : Option Nat := none) :=
  let r : Payment String String := ⟨tenant,payee,"RUB",amount,false⟩
  Entry.mk rent id (t day) (match own with | none => Posting.pay r | some n => .payAllocated r n : Posting String String String)
private def letter (sender : String) : Notice String String := {
  deal := sale.id,right := rent,sender,addressedTo := tenant,namedCreditor := fund,identifiesScope := true,
  sent := t 7 9,delivery := .received (t 7 12),form := .signedPaper}
private def paid : F := {book with notices := [letter owner],payments := [payment "платёж" fund 8 4000]}
private def balances (f : Facts) (b := paid) (day := 8) (asOf := 8) := do
  let doc ← f.fileThrough lease b (t day) (t asOf)
  let s ← (doc.atTime (t day)).mapError Problem.core
  return (s.finding,s.holder,s.remaining,s.discharged,s.otherUnapplied)

example :
    review facts = .ok (.written,.written,.compliant,false) ∧
    review {facts with instruments := [paper (.electronic true true)]} = .ok (.written,.written,.compliant,false) ∧
    review {facts with instruments := [paper (.exchangedDocuments true true)]} = .ok (.written,.written,.compliant,false) ∧
    review {facts with instruments := [paper (.writtenOffer true true)]} = .ok (.written,.written,.compliant,false) ∧
    review {oral with instruments := [paper (.electronic true false)]} = .ok (.written,.oral,.evidenceMissing,true) ∧
    review {oral with instruments := [{(paper (.paper true)) with ref := {ref with rights := some ["другой месяц"]}}]} =
      .ok (.written,.oral,.evidenceMissing,true) ∧
    review {oral with originalForm := none,independentMinimum := .oral} = .ok (.oral,.oral,.compliant,false) ∧
    review {oral with originalForm := none,independentMinimum := .written} = .ok (.written,.oral,.evidenceMissing,true) ∧
    review {oral with otherProof := .termsEstablishedIndependently,provedOn := some (t 8)} =
      .ok (.written,.oral,.establishedByOtherProof,true) ∧
    review {oral with agreedForConclusion := .written} = .ok (.written,.oral,.notConcluded,true) ∧
    review {oral with writingRule := .expressInvalidity} = .ok (.written,.oral,.invalid,true) := by
  repeat' first | apply And.intro | rfl

private def judgment : Validation String String := ⟨ref,fund,owner,fund,t 10⟩
example :
    review notarized = .ok (.notarial,.written,.invalid,false) ∧
    review {notarized with formSettledOn := none} = .ok (.notarial,.written,.evidenceMissing,false) ∧
    review {notarized with instruments := [paper (.notarized true true)]} = .ok (.notarial,.notarial,.compliant,false) ∧
    review {notarized with validation := some judgment} 9 = .ok (.notarial,.written,.invalid,false) ∧
    review {notarized with validation := some judgment} 10 = .ok (.notarial,.written,.validatedByCourt,false) ∧
    review {notarized with validation := some {judgment with claimant := tenant}} 10 = .error .judgment ∧
    balances notarized = .ok (.defectiveForm .invalid,owner,6000,4000,0) ∧
    balances {notarized with validation := some judgment} paid 8 10 = .ok (.passed,fund,6000,4000,0) ∧
    balances notarized {paid with notices := [letter fund]} = .ok (.defectiveForm .invalid,owner,10000,0,4000) ∧
    balances notarized {paid with notices := [{(letter owner) with form := .oral}]} =
      .ok (.defectiveForm .invalid,owner,10000,0,4000) ∧
    balances oral = .error .formEvidence ∧ oral.principalTotals lease paid (t 8) (t 8) = .ok (6000,4000) ∧
    oral.principalTotals lease {paid with notices := []} (t 8) (t 8) = .error .formEvidence := by
  repeat' first | apply And.intro | rfl

private def partialFile (rows : List (Entry String (Posting String String String))) :=
  {paid with scope := {principal := .amount 4000},payments := rows}
example :
    balances notarized (partialFile [payment "фонду" fund 8 8000]) =
      .ok (.defectiveForm .invalid,owner,6000,4000,4000) ∧
    balances notarized (partialFile [payment "на свою" owner 7 3000 (some 3000),payment "фонду" fund 8 4000]) =
      .ok (.defectiveForm .invalid,owner,3000,7000,0) ∧
    balances notarized (partialFile [payment "на указанную" owner 7 3000 (some 0),payment "фонду" fund 8 4000]) =
      .ok (.defectiveForm .invalid,owner,6000,4000,3000) ∧
    balances notarized (partialFile [payment "не уточнено" owner 7 3000,payment "фонду" fund 8 4000]) =
      .error (.core .paymentAllocation) := by repeat' first | apply And.intro | rfl

private def entry (kind : EntryKind) (day : Nat) : RegistryEntry String String := ⟨ref,"ЕГРН",kind,t day⟩
private def registered := {facts with entries := [entry .application 6,entry .orderToRegister 9,entry .registered 12]}
private def purchaser (day : Nat) (knows : Knowledge) : Reliance String String :=
  ⟨"покупатель здания",lease,rent,t day,knows⟩
private def effect (f : Facts) (day : Nat) (knows := Knowledge.neitherKnewNorShouldKnow) :=
  f.effectOn book (purchaser day knows) (t 20)
example :
    balances registered = .ok (.passed,fund,6000,4000,0) ∧ effect registered 5 = .ok .noTransfer ∧
    effect registered 10 = .ok .protectedThirdParty ∧ effect registered 10 .knewOrShouldKnow = .ok .informedThirdParty ∧
    effect registered 10 .unresolved = .ok .knowledgeEvidence ∧ effect registered 12 .unresolved = .ok .registered ∧
    effect {registered with entries := [{(entry .registered 7) with ref := {ref with deal := "другая сделка"}}]} 12 =
      .ok .protectedThirdParty ∧
    effect {registered with publicity := .differentRegistry "иной реестр"} 12 = .ok .protectedThirdParty ∧
    effect {registered with publicity := .exempt} 8 = .ok .registrationNotRequired ∧
    effect {facts with publicity := .specialRule} 8 = .error .specialLaw ∧
    effect {notarized with entries := [entry .registered 7]} 8 = .ok .noTransfer := by
  repeat' first | apply And.intro | rfl

private def futureSale : Sale String String := ⟨owner,tenant,"автомобиль",90000⟩
private def price := Future.Right.salePrice futureSale "продажа" "цена" "RUB" (t 8) {maturity := .fixed ⟨20,20,by decide⟩}
private def financing : Future.Deal String String String := {
  id := "финансирование",assignor := owner,assignee := fund,agreed := t 5,description := {selection := .each}}
private def futurePaper : Facts := {facts with source := price.contract,originalRegistry := none,instruments :=
  [{(paper (.electronic true true)) with ref := ⟨price.contract,financing.id,owner,fund,some [price.claim.id]⟩}]}
private def future (f : Facts) (day : Nat) := do
  let s ← f.futureThrough financing price {register := ⟨t 25,[],[]⟩} (t day) (t day)
  return (s.stage,← s.provenance |>.mapError Sum.inl)
example :
    future futurePaper 5 = .ok (.notArisen,[]) ∧
    future futurePaper 8 = .ok (.identified .futureAtOrigin (t 8),[⟨owner,t 8,90000⟩,⟨fund,t 8,90000⟩]) ∧
    future {futurePaper with originalForm := some .notarial} 8 =
      .ok (.identified .futureAtOrigin (t 8),[⟨owner,t 8,90000⟩]) := by repeat' first | apply And.intro | rfl

end Obligations.AssignmentFormExamples
