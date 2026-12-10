import Obligations.AssignmentRemedies
import Obligations.SolidaryAssignment
import Obligations.ClaimScopeExamples

namespace Obligations.CessionAdmissionExamples
open ClaimTransfer ClaimTransfer.Admission
open Surety (Moment)
private abbrev Asset := SecurityPayment.Asset String
private abbrev C := Case String String Asset
private def t (day : Nat) (hour := 18) : Moment := ⟨day,hour⟩
private def lease := ClaimTransferExamples.lease
private def c : C := {ledger := lease}
private def m := lease.proposal.move
private def old := m.fromParty
private def fund := m.toParty
private def tenant := m.debtor
private def other := "сокредитор"
private def a (who : String) (day : Nat) (waiver := false) : Assent String String :=
  ⟨lease.proposal.id,m,who,t day,waiver⟩
private def signed (who : String) (day : Nat) : Judgment String String := ⟨lease.proposal.id,m,who,t day⟩
private def state (x : C) (day asOf : Nat) := do
  let f ← x.fileThrough (t day) (t asOf)
  let s ← (f.atTime (t day)).mapError Problem.core
  pure (s.finding,s.holder,s.holderBalance,s.discharged,s.toForward)
private def review (x : C) (day := 8) := (x.review (t day)).map fun r =>
  (r.required,r.missingAtTransfer,r.missingAtReview,r.covenantBroken,r.unpaidAdvance)
private def identity : C := {c with identity := .essential,knewMissingFor := [tenant]}
private def labelOnly : C := {c with identity := .declaredOnly}
private def lost := {identity with judgment := some (signed tenant 10)}
example :
    state labelOnly 8 8 = .ok (.passed,fund,10000,0,0) ∧ review labelOnly = .ok ([],[],[],true,0) ∧
    state identity 8 8 = .ok (.challengeable .statutoryApproval,fund,10000,0,0) ∧
    state lost 8 10 = .ok (.annulled .statutoryApproval,old,10000,0,0) ∧
    state {identity with assents := [a tenant 7]} 8 8 = .ok (.passed,fund,10000,0,0) ∧
    state {identity with judgment := some (signed other 7)} 8 8 = .error .adverseJudgment ∧
    state {identity with identity := .unresolved} 8 8 = .error .identityEvidence ∧
    review {identity with assents := [{(a tenant 5) with deal := "другая уступка"}]} =
      .ok ([tenant],[tenant],[tenant],false,0) ∧
    state {identity with ledger := {lease with terms := {assignmentForbidden := true}},assents := [a tenant 5]} 8 8 =
      .ok (.lawProhibits,old,10000,0,0) ∧
    state {identity with ledger := {lease with claim := {lease.claim with character := .maintenance}}} 8 8 =
      .ok (.personal,old,10000,0,0) := by repeat' first | apply And.intro | rfl

private def team : C := {c with group := .partnership [old,tenant,other,other],assents := [a tenant 5]}
private def collective : C := {c with group := .solidary [old,other] none,assents := [a tenant 5]}
private def arrange (voters : Voters String) (day := 5) : Arrangement String String := ⟨m.right,true,t day,voters⟩
example :
    review team = .ok ([tenant,other],[other],[other],false,0) ∧
    review {team with assents := [a tenant 5,a other 7]} = .ok ([tenant,other],[other],[],false,0) ∧
    review collective = .ok ([other],[other],[other],false,0) ∧
    review {collective with group := .solidary [old,other] (some (arrange .free))} = .ok ([],[],[],false,0) ∧
    review {collective with group := .solidary [old,other] (some (arrange .free 7))} =
      .ok ([other],[other],[other],false,0) ∧
    review {collective with group := .solidary [old,other,fund] none} = .error .groupMembership ∧
    review {collective with group := .solidary [old,other] (some (arrange (.only [tenant])))} = .error .groupMembership := by
  repeat' first | apply And.intro | rfl

private def grain : C := {c with ledger := {lease with
  claim := {lease.claim with item := .goods "пшеница",monetary := false,quantity := 100}}}
private def informed : Notice String String := {
  deal := lease.proposal.id,right := m.right,sender := old,addressedTo := tenant,namedCreditor := fund,
  identifiesScope := true,form := .signedPaper,sent := t 6,delivery := .received (t 7)}
private def row (id : String) (day : Nat) (item : Asset) (recipient : String) (q : Nat) :=
  Entry.mk m.right id (t day) (Posting.pay (Key := String) ⟨tenant,recipient,item,q,false⟩)
private def freight (title : BurdenTitle) : C := {grain with ledger := {grain.ledger with
  proposal := {lease.proposal with destination := .substantial title},notices := [informed],
  payments := [row "поставка" 8 grain.ledger.claim.item old 100]}}
example :
    state (freight .passed) 8 8 = .ok (.passed,fund,0,100,100) ∧
    state (freight .stayed) 8 8 = .ok (.noShareTransferred,old,0,100,0) ∧
    state (freight .unresolved) 8 8 = .error (.core .burdensomeTitle) ∧
    (freight .unresolved).ledger.principalTotals (t 8) = .ok (0,100) ∧
    state {(freight .passed) with assents := [a tenant 5]} 8 8 = .ok (.passed,fund,100,0,0) := by
  repeat' first | apply And.intro | rfl

private def cost (id : String) (day : Nat) (e : CostEvent String String) := Entry.mk lease.proposal.id id (t day) e
private def expenses : Costs String String := {
  currency := "RUB",debtorIsIndividual := false,applyPlenum18 := true,fromOldAtOpening := 50
  entries := [cost "аванс" 5 (.reimbursed fund tenant "RUB" 100),
              cost "перевозка" 7 (.incurred tenant "RUB" 500 200 true true),
              cost "доплата" 9 (.reimbursed old tenant "RUB" 150)]}
private def advance (n : Nat) : C := {grain with covenant := .advance "RUB" n,costs := some expenses}
private def loss : LossAssessment String String := {
  deal := lease.proposal.id,move := m,currency := "RUB",effective := t 8,proven := 700,includedInNecessaryCosts := 300,
  penalty := ⟨150,150,100⟩}
private def relief (x : C) (day : Nat) (assessment := some loss) := (x.reliefAt (t day) "RUB" assessment).map fun r =>
  (r.necessary.solidary.remaining,r.maySuspend,r.compensation,r.againstAssignor lease.proposal id)
example :
    review (advance 200) = .ok ([],[],[],true,50) ∧ review (advance 150) = .ok ([],[],[],false,0) ∧
    review {(advance 200) with assents := [a tenant 5]} = .ok ([],[],[],true,50) ∧
    review {(advance 200) with assents := [a tenant 5 true]} = .ok ([],[],[],false,0) ∧
    relief (advance 200) 8 = .ok (150,true,⟨100,300⟩,some ⟨old,tenant,.perform 400⟩) ∧
    relief (advance 200) 9 = .ok (0,false,⟨100,300⟩,some ⟨old,tenant,.perform 400⟩) ∧
    relief (advance 150) 8 = .ok (150,true,⟨0,0⟩,none) ∧
    relief (advance 200) 8 none = .ok (150,true,⟨0,0⟩,none) ∧
    relief (advance 200) 8 (some {loss with includedInNecessaryCosts := 301}) = .error .costEvidence ∧
    relief labelOnly 8 (some {loss with proven := 400,includedInNecessaryCosts := 0}) =
      .ok (0,false,⟨100,300⟩,some ⟨old,tenant,.perform 400⟩) := by repeat' first | apply And.intro | rfl

example :
    let x := advance 200
    let paid := {x with ledger := {x.ledger with
      payments := [row "всё поставлено" 8 x.ledger.claim.item fund 100]}}
    relief paid 8 = .ok (150,false,⟨100,300⟩,some ⟨old,tenant,.perform 400⟩) := by rfl

private def withdrawal (clause : Bool) : UnilateralExercise.Agreement String Unit :=
  ⟨"основной договор",tenant,old,.both,fun _ => {clause,noticeDays := 1}⟩
private def withdraw (x : C) (clause : Bool) (day : Nat) :=
  x.withdrawn (t day) (t 8) m.right (withdrawal clause) ⟨(),.received 8,true,true⟩
example : withdraw labelOnly false 9 = .ok false ∧ withdraw labelOnly true 8 = .ok false ∧
    withdraw labelOnly true 9 = .ok true ∧ withdraw c true 9 = .ok false := by
  repeat' first | apply And.intro | rfl

private def members : PluralObligation.Parties String 2 := {
  multiple := by decide,member := fun i => if i = 0 then old else other,opposite := tenant
  distinct := by decide
  outside := by decide}
private def co (signers : List (Assent String String)) : CoBook String String Asset 2 10000 := {
  source := {c with assents := signers,knewMissingFor := [other],ledger := {lease with
    notices := [informed],payments := [row "ранее" 5 lease.claim.item other 1000,row "сбор" 8 lease.claim.item fund 6000,
                 row "остаток" 10 lease.claim.item other 3000]}}
  openingMembers := members,seat := 0,openingDebt := PluralObligation.Account.start .solidaryCreditors
  terms := ⟨1,fun _ => 0⟩}
private def position (b : CoBook String String Asset 2 10000) (day := 8) := (b.atTime (t day) (t day)).map fun s =>
  (s.finding,s.members.member 0,s.members.member 1,s.debt.claimAmount 0,s.debt.claimAmount 1,s.unapplied)
private def distribution (day : Nat) (receipt : String) (seat : Fin 2) := do
  let s ← ((co [a other 5]).atTime (t day) (t day)).toOption
  let r ← s.collections.find? (fun (r : Collection String String 2) => r.id == receipt)
  let d ← r.equalShares
  d.claim r.members id seat
example :
    position (co [a other 5]) 5 = .ok (.beforeTransfer,old,other,9000,9000,0) ∧
    position (co [a other 5]) 6 = .ok (.passed,fund,other,9000,9000,0) ∧
    position (co [a other 5]) 8 = .ok (.passed,fund,other,3000,3000,0) ∧
    position (co [a other 5]) 10 = .ok (.passed,fund,other,0,0,0) ∧
    distribution 8 "ранее" 0 = some ⟨other,old,.perform 500⟩ ∧
    distribution 8 "сбор" 1 = some ⟨fund,other,.perform 3000⟩ ∧
    distribution 10 "остаток" 0 = some ⟨other,fund,.perform 1500⟩ ∧
    position (co [a tenant 5]) 8 = .ok (.challengeable .statutoryApproval,fund,other,3000,3000,0) ∧
    position {(co []) with source := {(co []).source with group := .solidary [old,other] (some (arrange .free))}} = .ok (.passed,fund,other,3000,3000,0) ∧
    position {(co []) with source := {(co []).source with group := .solidary [old,"другое лицо"] none}} =
      .error (.review .groupMembership) ∧
    position {(co [a other 5]) with demands := [⟨other,t 7,true⟩]} = .error (.direction .anotherClaimant) := by
  repeat' first | apply And.intro | rfl

private def serial (destination : DestinationChange) : Series String String Asset :=
  let next := {lease.proposal with
    id := "вторая",move := {m with fromParty := fund,toParty := "банк",effective := t 8},destination}
  let note := {informed with deal := next.id,sender := fund,namedCreditor := "банк",sent := t 8,delivery := .received (t 9)}
  {base := {grain.ledger with notices := [informed,note],payments := [row "отгрузка" 10 grain.ledger.claim.item fund 90]},
   subsequent := [⟨next,none⟩]}
private def chainResult (destination : DestinationChange) := ((serial destination).atTime (t 10)).map fun s =>
  (s.account.holder,s.account.remaining,s.collected fund "банк")
example : chainResult .ordinary = .ok ("банк",100,0) ∧
    chainResult (.substantial .passed) = .ok ("банк",10,90) ∧
    chainResult (.substantial .stayed) = .ok (fund,10,0) ∧
    chainResult (.substantial .unresolved) = .error .burdensomeTitle := by
  repeat' first | apply And.intro | rfl

end Obligations.CessionAdmissionExamples
