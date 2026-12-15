import Audit.BookNoticeInstruction
import Audit.BookNoticeBalance
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests ClaimTransfer Consistency Composition
open BookSuretyPayment BookChronology
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000

theorem letterRow {K P X : Type} [DecidableEq K] [DecidableEq P]
    (V : X → Type) (p : ConsecutivePayments K P) (d : Distribution)
    (m : Resale K P) (day : Nat) (cut : Moment) (g : DealFacts K P)
    (deal : ResaleOK p d m day cut) (terms : BookReadings.Terms)
    (xs : Lawsuits K P) (r : BookReadings.Profile) (o : Full (ivFields K P V))
    (extra : List (LinkReport K P)) (quiet : ∀ row ∈ extra, row.notified = false) :
    let q := (titleFile p d m cut g).proposal
    let n := sentNotice q m.delivered m.buyer m.proved m.elapsed
    fits (letterItem p m V) terms xs r o ↔
      readNotice q m.delivered m.elapsed n extra = .ok (recordedIV o .advice) := by
  dsimp only
  rw [← noticeWitness p d m day cut g deal extra quiet]
  constructor
  · rintro ⟨v,h,posted⟩
    have eq := ((line_exact o .advice v none none).mp posted).1
    rw [eq]
    exact h
  intro h
  exact ⟨recordedIV o .advice,h,(line_exact o .advice _ none none).mpr
    ⟨rfl,(fun _ e => by cases e),fun _ e => by cases e⟩⟩

variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash : Nat)
local notation "D" => allocation e cash

def withMail :=
  documented D ∧ timeline D ∧
  (∀ acct, TitleOK limited D provedIV endDate enteredIV acct →
    (noticeLedger D).atTime enteredIV.received = .ok acct) ∧
  (∀ extra : List (LinkReport String String), (∀ row ∈ extra, row.notified = false) →
    ∀ v, Witness AssignmentNoticeConsistency.model (letter limited provedIV) v ↔
      readNotice (noticeLedger D).proposal provedIV.delivered provedIV.elapsed (buyerNotice D) extra = .ok v) ∧
  noticeData D (successor e cash) ∧ noticeRoute D = rebuild D

theorem withMail_iff : withMail e cash ↔ junior e cash < 1000 := by
  constructor
  · exact fun h => (document_iff ..).mp h.1
  intro live
  have deal := (transfer e cash).mpr (readyToSell e cash live)
  exact ⟨(document_iff ..).mpr live,letterSchedule _,fun _ ok => (samePosting _).trans ok.posted,
    noticeWitness limited D provedIV 5 endDate enteredIV deal,noticeBalance e cash live,routeStable e cash⟩

def mailedCase (s : Stage) :=
  caseFor part objected intact yes seq e cash s ∧
  if s = .absent then ¬ withMail e cash ∧ noticeRoute D = none else withMail e cash

theorem mailed105 (s : Stage) :
    verdict105 e cash = some s ↔ mailedCase part objected intact yes seq e cash s := by
  unfold mailedCase
  rw [← decisionFor]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  have eq : stage e cash = s := by
    unfold verdict105 at h
    split at h
    · exact Option.some.inj h
    contradiction
  subst s
  have bound := (amounts e cash).1
  split
  next absent =>
      have full := (classification e cash).2.2.2.mp absent
      rw [withMail_iff,routeStable]
      exact ⟨by omega,(noResale e cash full).2.2⟩
  next live =>
      have less := mt (classification e cash).2.2.2.mpr live
      exact (withMail_iff e cash).mpr (by omega)

theorem mailExamples :
    (noticedRace splitSale).positionAt endDate endDate [] = .error .debtorEvidence ∧
    (noticedRace splitSale).positionAt endDate endDate [ruling 150,ruling 0] = .error .debtorEvidence ∧
    ((noticedRace splitSale).positionAt endDate endDate [ruling 0]).toOption.join.map
      (fun p => p.assigned) = some 500 ∧
    (afterNotice splitSale).toOption.join.map (fun p => p.assigned) = some 350 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookEarlySale
