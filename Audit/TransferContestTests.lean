import Audit.TransferCommon
import Audit.TransferTraceTests

namespace Obligations.Audit.TransferContestTests
open TransferPriority TransferTraceTests FormationTests FormationTransferTests
open ClaimTransfer Priority
open Surety (Moment)
open CreditMoneyRegistry (Reading)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def offer (id who : String) (signed stamp : Moment) : Offer String :=
  let c : Bargain.Contract String String String :=
    {id,version := "1",document := "документ",assignor := sale.seller,assignee := who,
     description := deal.description,basis := .sale "RUB" (.fixed 2),closing := .underContract (.notBefore stamp)}
  let sign := fun a b => Bargain.Declaration.mk id c.version c.document .contract a b signed
  {contract := c,rights := [],history := terms.entries,
   facts := {completeThrough := ⟨11,0⟩,declarations := [sign sale.seller who,sign who sale.seller]}}

def senior := offer deal.id deal.assignee deal.agreed ⟨9,1⟩
def junior := offer "вторая" "банк" ⟨0,0⟩ ⟨9,2⟩
def tied := offer "вторая" "банк" ⟨0,0⟩ ⟨9,1⟩
def grant : Title String := ⟨deal.id,deal.assignee,⟨9,1⟩,2⟩
def base : Contest String :=
  {bundle := correct,offers := [junior,senior],original := [first,last],through := ⟨11,0⟩}

def paidBank := wire "остаток" 10 "банк" 2
def protectedWire : TransferDelta.Wire String :=
  {paidBank with event := .protectedAtOther deal.assignee ⟨sale.buyer,"банк","RUB",2,false⟩ 2}
def knowledge (p : String) (how : Awareness) : Knowledge String String :=
  ⟨"цена",deal.id,p,how,⟨9,2⟩,⟨10,0⟩⟩
def evidence (n : Nat) : DebtorFinding String String :=
  ⟨"цена","остаток",deal.id,"вторая","банк",.established n,⟨10,0⟩⟩
def wrong : Contest String :=
  {base with
    bundle := sample [first,protectedWire] [a,⟨protectedWire,z.part⟩],
    original := [first,paidBank],evidence := [evidence 2],
    facts := [knowledge sale.seller .knew,knowledge "банк" .shouldHaveKnown]}

theorem order :
    title base ⟨9,0⟩ = none ∧ title base ⟨9,1⟩ = some grant ∧
    title base ⟨10,0⟩ = some grant ∧
    title {base with offers := [senior,junior]} ⟨10,0⟩ = some grant ∧
    (race {base with offers := [tied,senior]}).atTime ⟨10,0⟩ ⟨10,0⟩ = .error .sameMoment :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem bearing :
    report wrong paidBank ⟨10,0⟩ = .ok (some ⟨grant,"банк",2,true,true⟩) ∧
    report {wrong with facts := [knowledge sale.seller .knew]} paidBank ⟨10,0⟩ =
      .ok (some ⟨grant,"банк",2,true,false⟩) ∧
    report {wrong with through := ⟨9,0⟩} paidBank ⟨10,0⟩ = .error .knowledge :=
  ⟨rfl,rfl,rfl⟩

theorem resolvedCases :
    inspectAt base ⟨9,0⟩ = true ∧ inspectAt base ⟨10,0⟩ = true ∧
    inspectAt wrong ⟨10,0⟩ = true ∧
    inspectAt {wrong with evidence := []} ⟨10,0⟩ = false ∧
    inspectAt {wrong with evidence := [evidence 1]} ⟨10,0⟩ = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem combined (s : Reading) : check file s days [base] = true ∧ check file s days [wrong] = true := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem gaps :
    review days {wrong with original := [first,protectedWire],evidence := []} = false ∧
    review days {wrong with through := ⟨9,0⟩} = false ∧
    review days {base with offers := [senior,tied]} = false ∧
    review days {base with offers := [junior]} = false ∧
    review days {base with original := [first,last,wire "лишний" 11 "банк" 2]} = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem received :
    ((race wrong).positionAt ⟨10,0⟩ ⟨10,0⟩ wrong.evidence).map
      (fun p => p.map (fun v => (v.discharged,v.assigned,v.actuallyReceived))) =
        .ok (some (5,0,0)) := rfl

def partialWire : TransferDelta.Wire String :=
  {protectedWire with event := .protectedAtOther deal.assignee ⟨sale.buyer,"банк","RUB",2,false⟩ 1}
def partialCase : Contest String :=
  {wrong with
    bundle := sample [first,partialWire] [a,⟨partialWire,some (.part ⟨3,4⟩)⟩]
    evidence := [evidence 1]}
def partialDays :=
  [CreditMoneyLifeTests.early,middle,
   CreditMoneyLifeTests.slice 10 [bill] [{rest with extent := .part ⟨3,4⟩},part]]

theorem partialAccepted (s : Reading) : check file s partialDays [partialCase] = true := by
  cases s <;> rfl

def input : TransferRisk.History String :=
  ⟨"цена",sale.seller,⟨sale.buyer,"банк","RUB",2,false⟩,grant,
   [⟨"вторая","банк",⟨9,2⟩,0⟩],wrong.facts,wrong.through⟩

def assess (e : SeveralDebtors.PersonalEvent) : Consistency.Assessment (TransferCommon.History String) Unit :=
  ⟨⟨partialCase,paidBank,input,1,⟨True,True,False⟩,e⟩,⟨10,0⟩,⟨10,0⟩,()⟩

theorem admissible (e : SeveralDebtors.PersonalEvent) : TransferCommon.valid (assess e) := by
  exact ⟨rfl,rfl,⟨[first,paidBank],rfl,.tail _ (.head _)⟩,rfl,rfl,rfl,rfl,rfl,⟨grant,"банк",2,true,true⟩,rfl⟩

theorem common (e : SeveralDebtors.PersonalEvent) :
    ∃ o, Consistency.Composition.Witness (TransferCommon.model String) (assess e) o ∧
      o.split.holder = deal.assignee ∧ o.split.share = 1 ∧ o.risk.amountPaid = 2 ∧
      ¬ o.answer ⟨"банк",sale.buyer,.perform 1⟩ ∧
      (o.answer ⟨deal.assignee,sale.buyer,.perform 1⟩ ↔ e = .periodExpires) := by
  obtain ⟨o,w⟩ := TransferCommon.joint String (assess e) (admissible e)
  have linked : TransferCommon.connected (assess e) o := w.1.1
  obtain ⟨r,_,firstEq,_,holder,share,_,reply⟩ := linked
  have risk : o.risk = ⟨grant,"банк",2,true,true⟩ :=
    Option.some.inj (Except.ok.inj (r.symm.trans (by rfl)))
  have who : o.split.holder = deal.assignee := holder.trans (congrArg Grant.recipient firstEq)
  refine ⟨o,w,who,share,by rw [risk],?_,?_⟩
  · rw [reply]
    intro bad
    have impossible : "банк" = deal.assignee := bad.2.1.trans who
    contradiction
  rw [reply,who]
  cases e <;> simp [assess,partialCase,wrong,sample,invoice,Formation.price,paidBank,
    SeveralDebtors.ClaimFacts.PassesTwoChecks,SeveralDebtors.PersonalEvent.apply]

end Obligations.Audit.TransferContestTests
