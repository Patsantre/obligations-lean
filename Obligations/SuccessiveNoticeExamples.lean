import Obligations.TransferDocuments
import Obligations.ClaimScopeExamples

namespace Obligations.SuccessiveNoticeExamples
open ClaimTransfer
open Surety (Moment)
private abbrev Asset := SecurityPayment.Asset String
private abbrev Chain := Series String String Asset
private abbrev Post := Posting String String Asset
private def base := ClaimScopeExamples.splitLease
private def t (d h : Nat) : Moment := ⟨d,h⟩
private def tenant := base.claim.debtor
private def old := base.claim.creditor
private def fund := base.proposal.move.toParty
private def bank := "банк"
private def p := base.proposal
private def next : Proposal String String := {
  id := "У2",move := ⟨base.claim.id,tenant,fund,bank,t 8 9⟩,route := .agreement true true}
private def third : Proposal String String := {
  id := "У3",move := ⟨base.claim.id,tenant,bank,"фактор",t 10 8⟩,route := .agreement true true}
private def msg (move : Proposal String String) (who : String) (received : Moment) : Notice String String := {
  deal := move.id,right := move.move.right,sender := who,addressedTo := tenant,namedCreditor := move.move.toParty
  identifiesScope := true,form := .authenticatedElectronic,sent := move.move.effective,delivery := .received received}
private def firstLetter := msg p old (t 11 9)
private def secondLetter := msg next bank (t 9 9)
private def proof (move : Proposal String String) (whenGiven : Moment) : TransferProof String String :=
  ⟨move.id,move.move.right,move.move.fromParty,move.move.toParty,tenant,move.move.fromParty,.agreement,whenGiven,true⟩
private def chain : Chain := {
  base := {base with notices := [firstLetter,secondLetter],proofs := [proof p (t 10 9),proof next (t 12 9)]}
  subsequent := [⟨next,none⟩]}
private def letters (c : Chain) (ls : List (Notice String String)) (es : List (TransferProof String String) := []) : Chain :=
  {c with base := {c.base with notices := ls,proofs := es}}
private def row (id : String) (d h : Nat) (e : Post) := Entry.mk base.claim.id id (t d h) e
private def pay (dest : String) (n : Nat) (retained := 0) : Post :=
  .payAllocated ⟨tenant,dest,base.claim.item,n,false⟩ retained
private def sendOn (origin fromP toP : String) (n : Nat) : Post :=
  .forward origin ⟨fromP,toP,base.claim.item,n,false⟩
private def wires (c : Chain) (rs : List (Entry String Post)) : Chain :=
  {c with base := {c.base with payments := rs}}
private def operations := [row "до второй уступки" 7 12 (pay old 1000),
  row "новому" 9 15 (pay bank 1000),row "устаревший адрес" 11 13 (pay fund 500),
  row "дошло" 12 14 (sendOn "устаревший адрес" fund bank 300),
  row "по первой проводке" 13 9 (sendOn "до второй уступки" old fund 1000),
  row "оставшаяся аренда" 14 9 (pay old 6000 6000)]
private def file := wires chain operations
private def suggestion (c : Chain) (d h : Nat) := (c.adviceAt (t d h)).map fun g =>
  (g.notifiedPayee,g.lastDeal,g.missing,g.mayAlsoPay)
private def balances (c : Chain) (day hour : Nat) := (c.atTime (t day hour)).map fun s =>
  (s.account.holder,s.account.retained,s.account.holderBalance,s.account.discharged,s.account.misdirected)
private def internal (c : Chain) (d h : Nat) := (c.atTime (t d h)).map fun s =>
  (s.collected old fund,s.collected fund bank)

example :
    suggestion file 8 18 = .ok (old,none,[],none) ∧
    suggestion file 9 10 = .ok (bank,some next.id,[p.id,next.id],none) ∧
    suggestion file 10 10 = .ok (bank,some next.id,[next.id],none) ∧
    suggestion file 11 10 = .ok (bank,some next.id,[next.id],none) ∧
    suggestion file 12 10 = .ok (bank,some next.id,[],none) ∧
    balances file 7 18 = .ok (fund,6000,3000,1000,0) ∧
    balances file 8 9 = .ok (bank,6000,3000,1000,0) ∧
    balances file 9 18 = .ok (bank,6000,2000,2000,0) ∧
    balances file 11 18 = .ok (bank,6000,2000,2000,500) ∧
    balances file 12 18 = .ok (bank,6000,1700,2300,200) ∧
    balances file 14 18 = .ok (bank,0,1700,8300,200) ∧
    internal file 12 18 = .ok (1000,0) ∧ internal file 13 18 = .ok (0,0) := by
  repeat' first | apply And.intro | rfl

example :
    let notified := letters chain [msg p old (t 7 9),msg next fund (t 11 9)]
    let bankPaid := wires notified [row "по известному переходу" 9 9 (pay fund 1500),
      row "передача банку" 10 12 (sendOn "по известному переходу" fund bank 1500)]
    internal bankPaid 9 18 = .ok (0,1500) ∧ internal bankPaid 10 18 = .ok (0,0) ∧
    balances bankPaid 9 18 = .ok (bank,6000,2500,1500,0) ∧
    balances bankPaid 10 18 = .ok (bank,6000,2500,1500,0) ∧
    suggestion bankPaid 11 10 = .ok (bank,some next.id,[],none) ∧
    balances (wires chain [row "не по поручению" 9 12 (pay "другой банк" 4000)]) 10 9 =
      .ok (bank,6000,4000,0,0) := by repeat' first | apply And.intro | rfl

example :
    let byNew := letters chain [msg p old (t 7 9),{secondLetter with mayPayOldAgain := some (t 10 12)}]
    let after := wires byNew [row "после срока" 10 12 (pay fund 1000)]
    let bad := {(proof next (t 9 12)) with presentedTo := fund}
    let wrongAuthor := {(proof next (t 9 12)) with kind := .assignorConfirmation,issuer := bank}
    let undelivered := {secondLetter with delivery := .unproved}
    let disputed := letters chain [msg p old (t 7 9),undelivered]
    suggestion byNew 10 11 = .ok (bank,some next.id,[next.id],none) ∧
    suggestion byNew 10 12 = .ok (bank,some next.id,[next.id],some fund) ∧
    balances after 10 13 = .ok (bank,6000,3000,1000,0) ∧
    suggestion (letters chain [secondLetter] [bad,wrongAuthor]) 10 9 = .ok (bank,some next.id,[p.id,next.id],none) ∧
    suggestion disputed 10 13 = .error .noticeEvidence ∧
    (disputed.possibleAdviceAt (t 10 13)).map (fun answers => answers.map Advice.notifiedPayee) = .ok [fund,bank] ∧
    balances (wires disputed [row "фонду" 10 12 (pay fund 300)]) 10 13 = .error .noticeEvidence ∧
    balances (wires disputed [row "банку" 10 12 (pay bank 300)]) 10 13 = .ok (bank,6000,3700,300,0) ∧
    suggestion (letters chain [msg next fund (t 9 9)]) 10 9 = .ok (bank,some next.id,[p.id],none) := by
  repeat' first | apply And.intro | rfl

example :
    let last := msg third "фактор" (t 10 9)
    let f := letters {chain with subsequent := [⟨third,none⟩,⟨next,none⟩,⟨next,none⟩]}
      [firstLetter,msg next fund (t 12 8),last] [proof p (t 10 10),proof next (t 10 10),proof third (t 10 10)]
    let broken := {chain with subsequent := [⟨{next with move := {next.move with fromParty := old}},none⟩]}
    let conflict := {chain with subsequent := [⟨next,none⟩,⟨{next with route := .agreement true false},none⟩]}
    suggestion f 12 12 = .ok ("фактор",some third.id,[],none) ∧
    balances (wires f [row "после трёх уступок" 12 12 (pay "фактор" 1500)]) 12 18 =
      .ok ("фактор",6000,2500,1500,0) ∧
    balances broken 8 18 = .error .notSuccessive ∧ balances conflict 8 18 = .error .conflict ∧
    balances conflict 7 18 = .ok (fund,6000,4000,0,0) ∧
    balances file 21 12 = .error .incompleteHistory := by repeat' first | apply And.intro | rfl

private def doc : Material String := .document "договор аренды"
private def fact : Material String := .information "распределение обеспечительного платежа"
private def needs (deal : String) : Inventory String String := {
  right := base.claim.id,deal,requirements := [⟨doc,[.original,.certifiedCopy]⟩,⟨fact,[]⟩]}
private def given (m : Material String) (day : Nat) : Handover String String := {
  right := base.claim.id,deal := next.id,material := m,fromParty := fund,toParty := bank
  form := some .certifiedCopy,coversContents := true,received := some (t day 10)}
private def packet := {needs next.id with handed := [
  {(given doc 8) with form := some .copy},{(given fact 8) with coversContents := false},
  {(given doc 9) with toParty := tenant},given doc 10,given fact 12]}
private def duties (inv : Inventory String String) (c := file) (day := 10) :=
  (inv.outstanding c (t day 18)).map fun ds => ds.map fun x => (x.debtor,x.creditor,x.content)
private def give (deal : String) (n : Nat) (m : Material String) := Content.perform (SupplyAct.mk base.claim.id deal n m)

example :
    duties packet file 7 = .ok [] ∧ duties packet file 9 =
      .ok [(fund,bank,give next.id 3000 doc),(fund,bank,give next.id 3000 fact)] ∧
    duties packet = .ok [(fund,bank,give next.id 3000 fact)] ∧ duties packet file 12 = .ok [] ∧
    duties (needs p.id) file 14 = .ok [(old,fund,give p.id 4000 doc),(old,fund,give p.id 4000 fact)] ∧
    suggestion file 10 18 = .ok (bank,some next.id,[next.id],none) ∧
    duties (needs next.id) (wires chain [row "до основания" 7 12 (pay fund 4000)]) 10 = .ok [] := by
  repeat' first | apply And.intro | rfl

example :
    let whole := {chain with base := {chain.base with scope := {}}}
    file.claimsAt (t 12 18) (fun _ amount => amount) =
      .ok (some ⟨tenant,old,.perform 6000⟩,some ⟨tenant,bank,.perform 1700⟩) ∧
    (whole.mainHistory (t 12 18)).map (·.moves) = .ok [p.move,next.move] ∧
    (file.mainHistory (t 12 18)).map (·.moves) = .error .partialTitle := by
  repeat' first | apply And.intro | rfl

example :
    let invalid := {next with jointIntentToHarm := true,annulledOnDebtorSuit := true}
    let c := {chain with subsequent := [⟨invalid,some {contractualRestriction := true}⟩]}
    let paid := row "платёж банку" 10 12 (pay bank 800)
    let fromFund := letters c [msg invalid fund (t 9 9)]
    let fromBank := letters c [msg invalid bank (t 9 9)]
    balances (wires fromFund [paid]) 10 18 = .ok (fund,6000,3200,800,0) ∧
    balances (wires fromBank [paid]) 10 18 = .ok (fund,6000,4000,0,800) ∧
    duties (needs next.id) fromFund = .ok [] := by repeat' first | apply And.intro | rfl

example :
    let uncertain := {(msg p old (t 7 9)) with delivery := .unproved}
    let c := letters chain [uncertain,secondLetter] [proof p (t 8 12)]
    let c3 := letters {chain with subsequent := [⟨next,none⟩,⟨third,none⟩]}
      [msg p old (t 7 9),secondLetter,{(msg third bank (t 10 12)) with delivery := .unproved}]
    suggestion c 10 18 = .ok (bank,some next.id,[next.id],none) ∧
    balances (wires c3 [row "у прежнего" 11 12 (pay fund 100)]) 11 18 =
      .ok ("фактор",6000,4000,0,100) ∧
    balances (wires c3 [row "у банка" 11 12 (pay bank 100)]) 11 18 = .error .noticeEvidence ∧
    balances (wires c3 [row "у фактора" 11 12 (pay "фактор" 100)]) 11 18 =
      .ok ("фактор",6000,3900,100,0) := by repeat' first | apply And.intro | rfl

example :
    let byLaw := fun cause => {chain with subsequent := [⟨{next with route := .byLaw cause true},none⟩]}
    let inv := {needs next.id with requirements := [⟨doc,[]⟩]}
    duties inv (byLaw .suretyPayment) = .ok [(fund,bank,give next.id 4000 doc)] ∧
    duties inv (byLaw .succession) = .error .specialLaw ∧
    duties {inv with statutoryProvider := some "хранитель"} (byLaw .succession) =
      .ok [("хранитель",bank,give next.id 4000 doc)] ∧
    duties {inv with
      requirements := [⟨doc,[]⟩,⟨doc,[.copy,.certifiedCopy,.original]⟩]
      handed := [{(given doc 9) with form := some .copy}]} chain = .ok [] ∧
    duties {inv with requirements := [⟨doc,[]⟩,⟨doc,[.original]⟩]} chain = .error .conflict := by
  repeat' first | apply And.intro | rfl

end Obligations.SuccessiveNoticeExamples
