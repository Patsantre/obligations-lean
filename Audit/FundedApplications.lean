import Audit.FundedViews

namespace Obligations.Audit.FundedApplications
open ClaimTransfer Bargain Consistency RecipientPayment ThirdPartyPayment PaymentAllocation
open FundedSeries FundedViews ThirdPartyCalendar NoticeCalendar NoticeScenarios NoticeCopies
open Surety (Moment)
variable {D K P I Q R J : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (cuts : J → Moment)

inductive Index (J K P : Type) (face : Nat) where
  | source (i : ThirdPartyClaims.Topic)
  | share (i : Section)
  | letter (j : J) (v : AssignmentNoticeConsistency.History K P)
  | defence (j : J) (v : TransferredDefenceConsistency.History)
  | account (j : J) (z : ChainState K P face)

abbrev Uses (J : Type) := Index J K P (ThirdPartyReceipt.initial (receipt h r)).principal

def number : Uses h r J → Paragraphs.Paragraph
  | .source i => ThirdPartyClaims.paragraph i
  | .share i => paragraph i
  | .letter .. => ⟨.succession,3⟩
  | .defence .. => ⟨.succession,4⟩
  | .account .. => ⟨.succession,9⟩

def date : Uses h r J → Moment
  | .source _ => r.through
  | .share _ => ThirdPartyReceipt.effective (receipt h r)
  | .letter j _ | .defence j _ | .account j _ => cuts j

structure View (K P : Type) (face : Nat) where
  notice : NoticeDefences.Result K P
  state : ChainState K P face
  sums : Turnover

abbrev Readout := View K P (ThirdPartyReceipt.initial (receipt h r)).principal

structure Result (J : Type) where
  payment : ThirdPartyClaims.Outcome P I
  initial : State h r
  views : J → Readout h r
  assigned : K → Nat

abbrev Input (K P : Type) := List (Notice K P)

def parts : Uses h r J → Family.Part (Input K P) Unit (Result h r J)
  | .source i =>
    let p := ThirdPartyClaims.part (t := t) (Q := Q) (R := R) i
    ⟨_,_,_,_,_,_,p.localModel,⟨fun _ => p.inputs.facts (atDay h r.through).history,p.inputs.reading⟩,
      fun o => p.outcome o.payment,fun _ => p.applies (atDay h r.through)⟩
  | .share _ => Family.part ClaimTransferConsistency.model
      ⟨fun _ => (shares h r).history,id⟩ (fun o => numbers h o.payment)
  | .letter j v =>
    {Family.part AssignmentNoticeConsistency.model ⟨fun _ => v,id⟩
      (fun o : Result h r J => (o.views j).notice.advice) with
      applies := fun a => announced (atDate (book h r) a.history (cuts j)) v}
  | .defence j v =>
    {Family.part TransferredDefenceConsistency.model ⟨fun _ => v,id⟩
      (fun o : Result h r J => (o.views j).notice.dates.admits v.arisen) with
      applies := fun a => evidence (atDate (book h r) a.history (cuts j)) v}
  | .account j z =>
    {Family.part (AssignmentTurnoverConsistency.model K P Unit (SaleAct I) _)
      ⟨fun _ => PairTurnover.facts (book h r).series.base z ev r.through,id⟩
      (fun o : Result h r J => (s.seller,h.payment.payer,(o.views j).sums)) with
      applies := fun a => TurnoverCalendar.ledger (book h r) a.history (cuts j) = .ok z}

def apps : ParagraphSources.Applications (Uses h r J) (Input K P) Unit (Result h r J) where
  number := number h r
  part := parts h r ev cuts
  registered := by
    intro i
    cases i with
    | source i => exact ThirdPartyClaims.registered i
    | share i => exact FundedSeries.registered i
    | letter j v => change Paragraphs.Specializes (AssignmentNoticeConsistency.model (K := K) (P := P))
                      (Paragraphs.entry ⟨.succession,3⟩).statement
                    repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
    | defence j v => exact NoticeDefences.paragraph
    | account j z => exact PairTurnover.registered

def domain (a : Assessment (Input K P) Unit) :=
  let b := book h r
  a.cut = r.through ∧ a.knownThrough = r.through ∧ Ready h r ∧ Clean b ∧
  Completion r.through (letters r.copies) a.history ∧
  ∀ j, SeriesOpening.Begins b.series (cuts j) ∧
    NoticeJudgment.model.admissible (atDate b a.history (cuts j)) ∧
    ∃ z out, TurnoverCalendar.ledger b a.history (cuts j) = .ok z ∧
      PairTurnover.compute b.series.base z ev r.through = .ok out

def linked (xs : Input K P) (o : ThirdPartyClaims.Outcome P I)
    (z : State h r) (v : K → Nat) (j : J) (u : Readout h r) :=
  let b := book h r
  let c := chain h r (current b xs (cuts j))
  let rows := (PairTurnover.slice b.series.base u.state).atOld
  Composition.Witness NoticeJudgment.model (atDate b xs (cuts j)) u.notice ∧
  TurnoverCalendar.ledger b xs (cuts j) = .ok u.state ∧
  PairTurnover.compute b.series.base u.state ev r.through = .ok u.sums ∧
  SharedReceipts.respects (ReceiptCalendar.classify b ev) v rows ∧
  TurnoverRange.attainable b.series.base u.state ev r.through
    (SharedReceipts.total b.series.base.collectionRule v rows) ∧
  u.state.account.remaining + u.state.account.discharged =
    o.money.third.acquiredPrincipal + o.money.third.sellerPrincipal ∧
  ∃ ps rs, c.movesThrough (cuts j) = .ok (SeriesOpening.first c :: ps) ∧
    c.base.paymentRows (cuts j) = .ok rs ∧
    SeriesOpening.resumeFrom c ps rs z = .ok u.state

def possible (a : Assessment (Input K P) Unit) (o : Result h r J) :=
  Snapshot h r.through o.payment ∧ Origin h r o.payment o.initial ∧
    ∀ j, linked h r ev cuts a.history o.payment o.initial o.assigned j (o.views j)

def model := (apps h r ev cuts).dated (date h r cuts) (domain h r ev cuts) (possible h r ev cuts)

theorem applicable (ok : Ready h r) (i : ThirdPartyClaims.Topic)
    (active : (ThirdPartyClaims.part (t := t) (Q := Q) (R := R) i).applies (atDay h r.through)) :
    let p := ThirdPartyClaims.part (t := t) (Q := Q) (R := R) i
    p.localModel.admissible (p.inputs (atDay h r.through)) := by
  have clock : r.through.before r.through = false := by simp [Moment.before]
  let f := receipt h r
  have amounts : PaymentDischargeConsistency.settlement.admissible
      ⟨ThirdPartyReceipt.allocation f,r.through,r.through,()⟩ := by
    refine ⟨clock,?_,Nat.min_le_right ..⟩
    change min (ThirdPartyReceipt.gross f) (ThirdPartyReceipt.initial f).total ≤
      (ThirdPartyReceipt.initial f).total + (ThirdPartyReceipt.otherOpening f).total
    omega
  cases i with
  | paid p =>
    cases p with
    | recipient => exact clock
    | payer => exact ⟨clock,ok.1⟩
    | designation | discharge => exact amounts
    | funding =>
      have on : ThirdPartyReceipt.activates f := active
      refine ⟨?_,on.2⟩
      have day : (ThirdPartyReceipt.effective f).day ≤ r.through.day := ThirdPartyReceipt.reached f on.2
      change r.through.before (ThirdPartyReceipt.effective f) = false
      have zero : (ThirdPartyReceipt.effective f).withinDay = 0 := rfl
      simp [Moment.before,Nat.not_lt_of_le day,zero]
  | standards | claim | relativity => exact clock

theorem admissible (a : Assessment (Input K P) Unit) (ok : domain h r ev cuts a) :
    (model h r ev cuts).admissible a := by
  refine ⟨ok,?_⟩
  obtain ⟨xs,cut,known,unit⟩ := a
  obtain ⟨e,f,good,_,_,all⟩ := ok
  dsimp only at e f
  subst cut known
  cases unit
  intro i active
  cases i with
  | source i => exact applicable h r good i active
  | share i =>
    obtain ⟨o,w⟩ := snapshot h r good
    exact (opening h r o good w).1
  | letter j v =>
    have hv : announced (atDate (book h r) xs (cuts j)) v := active
    exact ⟨hv.2.1,hv.2.2.1⟩
  | defence j v => exact included (atDate (book h r) xs (cuts j)) v active
  | account j z =>
    obtain ⟨_,_,other,out,run,ok⟩ := all j
    have eq : z = other := Except.ok.inj (Eq.trans (Eq.symm active) run)
    subst other
    exact PairTurnover.valid (A := SaleAct I) _ z ev r.through (cuts j) out ok

end Obligations.Audit.FundedApplications
