import Audit.ThirdPartyBookTests
import Audit.BatchMixedPayments
import Audit.BatchTimingTests

namespace Obligations.Audit.BatchHandoverTests
open Consistency Composition PaymentAllocation ThirdPartyPayment ThirdPartyReceipt RecipientPayment
open BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchSettlementTests (input start extra line)
open BatchLiabilityTests (notices seen duty price)
open BatchFieldTests (one)
open BatchTimelineTests (middle answer updated fresh revised valid info)
open BatchWireTests (between)
open BatchTimingTests (standard)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def sales : Sales String String Unit :=
  ⟨"К","Д",⟨"подряд",(),10,1,.unsecured⟩,⟨"поставка",(),10,1,.unsecured⟩,by decide⟩
def tender : Tender sales :=
  ⟨.first,"посредник",{basis := .simplePaperFromAgent,identityProvedOn := some 5}⟩
def paid (basis : SarbashBasis) (auth : ProperRecipient.Authority) : ThirdPayment tender where
  file := ⟨⟨⟨⟨1000,0⟩,by decide,by decide⟩,{},{}⟩,
    ⟨⟨5,900⟩,auth,some ⟨⟨6,750⟩,by decide,by decide⟩⟩⟩
  payer := "плательщик"
  distinctFromDebtor := by decide
  distinctFromCreditor := by decide
  offer := ⟨.money true,.creditorKnewOrShouldKnow,.absent,false,true⟩
  isMoney := ⟨true,rfl⟩
  internalBasis := basis.internal

def file (day : Nat) (basis : SarbashBasis := .independentUncompensatedInterest)
    (auth : ProperRecipient.Authority := .unauthorized) : File tender :=
  ⟨⟨paid basis auth,basis⟩,day,none,false,"основание","наличные","переход"⟩

theorem variants : gross (file 5) = 0 ∧ gross (file 6) = 750 ∧
    gross (file 5 .independentUncompensatedInterest .authorized) = 900 ∧
    ThirdPartyClaims.amount (file 6 .agreedGift) = 0 := ⟨rfl,rfl,rfl,rfl⟩

def cash : BatchHandovers.Cash String Unit Nat :=
  ⟨sales,"цена","цена","посредник",tender.proof,
    ⟨file 6,ThirdPartyBookTests.standards (some 6),⟨True,False,False⟩,.limitationPleaded⟩⟩
def plan (k : String) : Line String Unit Nat :=
  if k = "наличные" then .cash cash else .wire between 4
def docs := ["банк","наличные","наличные"]
def second := BatchHandovers.event cash
def result := line 750 0 250 0 0
def changed := write updated second result
def mixed := model standard seen .sarbash plan fresh one docs

private def extract {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def initial := extract (Setoff.evaluate updated notices second.stamp) rfl
noncomputable def last := extract (Setoff.evaluate changed notices seen) rfl
theorem eval : Setoff.evaluate changed notices seen = .ok last := rfl
theorem run : replay notices start [middle,second] = some [answer,result] := by
  simp only [replay,BatchTimelineTests.first_run]
  rfl

theorem prior : BatchHandovers.aligned cash notices updated := by
  intro l ok
  have eq : l = initial := Except.ok.inj (ok.symm.trans
    (show Setoff.evaluate updated notices second.stamp = .ok initial from rfl))
  subst l
  exact ⟨rfl,rfl⟩


theorem remaining : last.book.remaining BatchLiabilityTests.query.key seen seen = .ok 0 := by rfl
theorem hist : last.book.history BatchLiabilityTests.query.key seen seen = .ok revised := by rfl
theorem admissible : mixed.admissible input := by
  obtain ⟨raw,p,steps⟩ := (Setoff.evaluate_iff_steps ..).mp eval
  have final : (BatchFields.model (BatchIdentityFields.queries fresh one) seen).admissible
      (BatchChronology.finalCase [middle,second] input [answer,result]) := by
    apply (BatchParagraphs.admissible ..).mpr
    exact ⟨rfl,raw,last,p,steps,fun _ =>
      ⟨⟨0,remaining⟩,info,⟨rfl,revised,hist,rfl⟩,valid⟩⟩
  refine ⟨⟨(show ordered seen [middle,second] from ⟨rfl,rfl⟩),[answer,result],run,final⟩,?_⟩
  intro rs computation
  cases Option.some.inj (computation.symm.trans run)
  have wire : BatchWireAgreement.matchesOpening between 4 notices start := by
    intro l ok
    have eq : l = BatchWireTests.initial := Except.ok.inj (ok.symm.trans BatchWireTests.before)
    subst l
    exact ⟨BatchWireTests.left,BatchWireTests.right⟩
  have dates : BatchTiming.linked standard between 4 start :=
    ⟨⟨rfl,rfl,rfl⟩,⟨duty "поставка" price,rfl,rfl,rfl⟩,⟨extra,rfl,rfl,rfl⟩,by decide⟩
  have funds : ready standard seen .sarbash notices updated "наличные" (.cash cash) :=
    ⟨rfl,⟨rfl,rfl,rfl,rfl,by decide⟩,prior,⟨rfl,rfl,rfl⟩,
      ⟨record middle answer extra,rfl,rfl,rfl⟩,
      ⟨record middle answer (duty "поставка" price),rfl,rfl,rfl⟩⟩
  exact ⟨⟨rfl,dates,wire⟩,funds,trivial⟩

theorem combined : ∃ x o, Witness mixed input ([answer,result],x) ∧
    BatchHandovers.report cash notices updated result o ∧
    o.money.third.sellerPrincipal = 250 ∧ o.money.third.acquiredPrincipal = 750 ∧
    o.money.received.excess = 0 ∧
    o.defence ⟨"плательщик","Д",.perform (SaleAct.fromKopecks 750)⟩ := by
  obtain ⟨⟨rs,x⟩,w⟩ := realizable standard seen .sarbash plan fresh one docs input admissible
  have replayed := (BatchTimeline.replay_iff ..).mpr w.1.1.2.1
  cases Option.some.inj (replayed.symm.trans run)
  have item : entry standard seen .sarbash notices updated "наличные" result (.cash cash) :=
    w.1.2.2.2.1
  obtain ⟨o,h⟩ := item.1
  have acq : o.money.third.acquiredPrincipal = 750 := h.2.2.2.2.1
  refine ⟨x,o,w,h,h.2.2.2.1,acq,h.2.2.2.2.2.1,?_⟩
  apply (h.2.2.2.2.2.2.1 _).mpr
  rw [acq]
  exact ⟨by decide,rfl,rfl,rfl,⟨True.intro,fun h => h.1⟩⟩

end Obligations.Audit.BatchHandoverTests
