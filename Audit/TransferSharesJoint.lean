import Audit.TransferSharesTime
import Audit.DatedRegistry

namespace Obligations.Audit.TransferSharesJoint
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferShares
open TransferContinuation (Plan Result chain)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

/-- Реконструкция. Оценка риска относится к первоначальной конкуренции.
Личное возражение квалифицируется отдельно для каждого кредитора. -/
structure History (P : Type) where
  src : Case P
  seen : Moment
  stop : Moment
  plan : Plan P
  choice : Allocation
  book : Answer P
  defence : P → SeveralDebtors.ClaimFacts
  event : P → SeveralDebtors.PersonalEvent

def amount (r : Result P) (who : P) :=
  (if r.seller = who then r.retained else 0) + (if r.holder = who then r.acquired else 0)

def eligible (h : History P) (v : Wire P) :=
  decide (v.right = h.src.contest.bundle.link.origin.target.duty) &&
    (TransferMulti.cutoff h.src h.stop h.plan).before v.time && !h.stop.before v.time &&
    marked h.src h.seen v

def series (h : History P) :=
  chain h.src (TransferMulti.cutoff h.src h.stop h.plan) h.book.prior h.plan

def rows (h : History P) :=
  (((series h).base.paymentRows h.stop).toOption.getD []).filter (marked h.src h.seen)

def input (h : History P) (v : Wire P) : TransferRisk.History P :=
  let c := h.src.contest
  let g := h.book.prior.title
  let rs := ((race c).atTime v.time h.seen).toOption.map Order.laterGrants
  ⟨v.right,(race c).right.claim.creditor,cash v,g,rs.getD [],
    (TransferArchive.material h.src h.seen).contest.facts,c.through⟩

def risk (h : History P) (v : Wire P) := TransferRisk.assess (input h v) v.time h.seen

def key (h : History P) (who : P) :=
  {h.src.contest.bundle.link.origin.target with creditor := who}

def claim (h : History P) (who : P) :=
  FormationClaims.history (key h who) (amount h.book.result who) (h.defence who) (h.event who)

def answers (h : History P) (who : P) :=
  FormationClaims.accepts (key h who) (amount h.book.result who)
    ⟨h.defence who,some (h.event who)⟩

structure Output (P : Type) where
  assessment : Wire P → Risk String P
  demand : P → FormationClaims.Question P → Prop

abbrev Index (P : Type) := Sum (Wire P) (P × Bool)

def date (stop : Moment) : Index P → Moment
  | .inl v => v.time
  | .inr _ => stop

def number : Index P → Paragraphs.Paragraph
  | .inl _ => ⟨.succession,10⟩
  | .inr (_,true) => ⟨.notion,0⟩
  | .inr (_,false) => ⟨.notion,2⟩

def part (P : Type) [DecidableEq P] : Index P → Family.Part (History P) Unit (Output P)
  | .inl v =>
    {Family.part (TransferRisk.localModel P)
      ⟨fun h => input h v,id⟩ (fun o => o.assessment v) with
      applies := fun a => v ∈ rows a.history}
  | .inr (who,_) =>
    {Family.part (PersonalDefenceConsistency.model P Nat)
      ⟨fun h => claim h who,id⟩ (fun o => o.demand who) with
      applies := fun a => amount a.history.book.result who ≠ 0}

def apps (P : Type) [DecidableEq P] :
    ParagraphSources.Applications (Index P) (History P) Unit (Output P) where
  number := number
  part := part P
  registered := by
    rintro (_|⟨who,b⟩)
    · exact (TransferRisk.apps P).registered ()
    cases b
    · exact (FormationClaims.apps P).registered false
    exact (FormationClaims.apps P).registered true

def domain (stop : Moment) (a : Assessment (History P) Unit) :=
  let h := a.history
  a.cut = stop ∧ h.stop = stop ∧ a.knownThrough = h.seen ∧
  assess h.src h.seen h.choice h.stop h.plan = .ok h.book

def common (a : Assessment (History P) Unit) (o : Output P) :=
  let h := a.history
  let r := h.book.result
  r.retained + r.acquired + r.performance + r.identity =
    h.src.contest.bundle.link.origin.principal ∧
  o.demand = answers h ∧
  ∀ v ∈ rows h, risk h v = .ok (some (o.assessment v)) ∧
    (o.assessment v).earlier = h.book.prior.title ∧
    (o.assessment v).paidTo = (cash v).recipient ∧ (o.assessment v).amountPaid = (cash v).quantity

def model (P : Type) [DecidableEq P] (stop : Moment) :=
  DatedRegistry.model (apps P) (date stop) (domain stop) common

def result (h : History P) : Output P :=
  ⟨fun v => ((risk h v).toOption.join).getD
    ⟨h.book.prior.title,(cash v).recipient,0,false,false⟩, answers h⟩

def check (h : History P) :=
  (rows h).all fun v => ((risk h v).toOption.join).isSome

end Obligations.Audit.TransferSharesJoint
