import Audit.TransferContest

namespace Obligations.Audit.TransferCommon
open ClaimTransfer Priority FormationTransfer TransferDelta TransferPriority
open Consistency Composition SeveralDebtors
open Surety (Moment)
open FormationClaims (Question accepts)
variable {P : Type} [DecidableEq P]

structure History (P : Type) where
  contest : Contest P
  row : Wire P
  input : TransferRisk.History P
  due : Nat
  facts : ClaimFacts
  event : PersonalEvent

structure Outcome (P : Type) where
  split : Split P
  risk : Risk String P
  answer : Question P → Prop

def key (h : History P) (who : P) :=
  {h.contest.bundle.link.origin.target with creditor := who}

def sourceOf (h : History P) :=
  source h.contest.bundle.link.origin h.contest.bundle.link.terms

def claim (h : History P) :=
  FormationClaims.history (key h h.input.first.recipient) h.due h.facts h.event

inductive Topic where | future | risk | notion | personal

def number : Topic → Paragraphs.Paragraph
  | .future => ⟨.succession,7⟩
  | .risk => ⟨.succession,10⟩
  | .notion => ⟨.notion,0⟩
  | .personal => ⟨.notion,2⟩

def part (P : Type) [DecidableEq P] : Topic → Family.Part (History P) Unit (Outcome P)
  | .future => Family.part (FormationTransfer.localModel P) ⟨sourceOf,id⟩ (fun o => o.split.stage)
  | .risk => Family.part (TransferRisk.localModel P) ⟨History.input,id⟩ Outcome.risk
  | .notion | .personal =>
    {Family.part (PersonalDefenceConsistency.model P Nat) ⟨claim,id⟩ Outcome.answer with
      applies := fun a => a.history.due ≠ 0}

def apps (P : Type) [DecidableEq P] :
    ParagraphSources.Applications Topic (History P) Unit (Outcome P) where
  number := number
  part := part P
  registered := by
    intro i
    cases i with
    | future => exact (FormationTransfer.apps P).registered ()
    | risk => exact (TransferRisk.apps P).registered ()
    | notion => exact (FormationClaims.apps P).registered true
    | personal => exact (FormationClaims.apps P).registered false

def valid (a : Assessment (History P) Unit) :=
  let h := a.history
  let c := h.contest
  let l := c.bundle.link
  a.knownThrough = a.cut ∧ h.row.time = a.cut ∧
  (∃ ws, raw c a.cut = .ok ws ∧ h.row ∈ ws) ∧
  inspectAt c a.cut = true ∧ ready l.origin l.terms a.cut = true ∧
  (reconcile l.origin l.terms a.cut h.due).isSome = true ∧
  TransferPriority.history c h.row a.cut = some h.input ∧
  validate c h.row a.cut = true ∧ ∃ r, report c h.row a.cut = .ok (some r)

def connected (a : Assessment (History P) Unit) (o : Outcome P) :=
  let h := a.history
  let c := h.contest
  let l := c.bundle.link
  report c h.row a.cut = .ok (some o.risk) ∧
  reconcile l.origin l.terms a.cut h.due = some o.split ∧
  o.risk.earlier = h.input.first ∧ o.risk.paidTo = h.input.payment.recipient ∧
  o.split.holder = o.risk.earlier.recipient ∧ o.split.share = h.due ∧ o.split.retained = 0 ∧
  (∀ q, o.answer q ↔ h.due ≠ 0 ∧ q.claimant = o.split.holder ∧
    q.respondent = l.origin.target.debtor ∧ q.requested = .perform h.due ∧
    (h.event.apply h.facts).PassesTwoChecks)

def model (P : Type) [DecidableEq P] := Family.model (apps P).atParagraph valid connected

theorem orderOf (c : Contest P) (w : Wire P) (t : Moment) (h : TransferRisk.History P)
    (time : w.time = t) (e : TransferPriority.history c w t = some h) :
    (race c).atTime t t = .ok ⟨some h.first,h.laterGrants⟩ := by
  unfold TransferPriority.history at e
  rw [time] at e
  cases ord : (race c).atTime t t with
  | error err => simp [ord,Except.toOption] at e; split at e <;> contradiction
  | ok o =>
    cases o with
    | mk first later =>
      cases first with
      | none => simp [ord,Except.toOption] at e; split at e <;> contradiction
      | some g =>
        simp [ord,Except.toOption] at e
        split at e <;> cases e <;> rfl

theorem joint (P : Type) [DecidableEq P] : JointlyRealizable (model P) := by
  rintro ⟨h,t,seen,reading⟩ validCase
  change valid ⟨h,t,seen,reading⟩ at validCase
  obtain ⟨eq,time,_,inspect,yes,has,fromRow,test,x,got⟩ := validCase
  change seen = t at eq
  subst seen
  cases reading
  let c := h.contest
  let l := c.bundle.link
  have whenPaid : h.row.time = t := time
  obtain ⟨z,calcZ⟩ := Option.isSome_iff_exists.mp has
  have agree := (FormationTransfer.exact l.origin l.terms t h.due z ((ready_iff ..).mp yes)).mp calcZ
  have ord := orderOf c h.row t h.input whenPaid fromRow
  obtain ⟨_,holder,share,kept,_⟩ :=
    singleHolder c t ((TransferPriority.inspect_iff ..).mp inspect) _ _ ord h.due z agree
  have safeRow := (validate_iff c h.row t).mp test
  rcases safeRow with absent | ⟨r,input,rep,src,_,risk,first,paid,_⟩
  · have impossible := Except.ok.inj (absent.symm.trans got)
    contradiction
  have same := Option.some.inj (src.symm.trans fromRow)
  subst input
  rw [whenPaid,TransferRisk.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at risk
  have future := agree.2.2.2.1
  rw [FormationTransfer.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at future
  let k := key h h.input.first.recipient
  let answer := accepts k h.due ⟨h.facts,some h.event⟩
  have defence (nz : h.due ≠ 0) : Witness (PersonalDefenceConsistency.model P Nat)
      ⟨claim h,t,t,()⟩ answer := by
    have q := FormationClaims.registered k h.due nz h.facts h.event t
    rw [FormationClaims.model,ParagraphSources.Applications.witness_iff,Family.witness_iff] at q
    exact q.2 true trivial
  refine ⟨⟨z,r,answer⟩,?_⟩
  change Witness (model P) ⟨h,t,t,()⟩ ⟨z,r,answer⟩
  rw [model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  constructor
  · refine ⟨rep,calcZ,first,paid,holder.trans (congrArg Grant.recipient first.symm),share,kept,?_⟩
    intro q
    change accepts k h.due _ q ↔ h.due ≠ 0 ∧ q.claimant = z.holder ∧ _
    rw [holder]
    rfl
  intro i active
  cases i with
  | future => exact future.2 () trivial
  | risk => exact risk.2 () trivial
  | notion | personal => exact defence active

theorem unique (a : Assessment (History P) Unit) (x y : Outcome P)
    (u : connected a x) (v : connected a y) : x = y := by
  have r := Option.some.inj (Except.ok.inj (u.1.symm.trans v.1))
  have s := Option.some.inj (u.2.1.symm.trans v.2.1)
  have f : x.answer = y.answer := by
    funext q
    apply propext
    rw [u.2.2.2.2.2.2.2 q,v.2.2.2.2.2.2.2 q,s]
  cases x
  cases y
  simp_all only [Outcome.mk.injEq,and_self]

open CreditMoneyCatalog CreditMoneyLife
open CreditMoneyRegistry (Reading)

theorem fromHistory (os : FormationCheck.Sources P) (s : Reading) (xs : List (Slice P))
    (cs : List (Contest P)) (ok : TransferPriority.check os s xs cs = true)
    (c : Contest P) (mc : c ∈ cs) :
    ∃ (out : CreditMoneyLifeSeries.Results xs), ∃ m : c.bundle.link.origin.target ∈ keys xs,
      (∀ d, FormationCase.consistent os s xs d out (FormationCase.answer d)) ∧
      ∀ v r, State.live v r ∈ out ⟨c.bundle.link.origin.target,m⟩ →
        ∀ ws, TransferPriority.raw c v.frame.time = .ok ws →
        ∀ w ∈ ws, w.time = v.frame.time →
        ∀ x, report c w v.frame.time = .ok (some x) →
        ∀ facts event, ∃ input o,
          let a : Assessment (History P) Unit :=
            ⟨⟨c,w,input,(r ()).due,facts,event⟩,v.frame.time,v.frame.time,()⟩
          valid a ∧ Witness (model P) a o ∧ o.risk = x ∧
          ∀ y, Witness (model P) a y → y = o := by
  obtain ⟨_,out,all,_,each⟩ := (TransferPriority.joint ..).mp ok
  obtain ⟨rev,⟨m,_,link⟩,_⟩ := each c mc
  refine ⟨out,m,all,?_⟩
  intro v r live ws readRows w mem time x rep facts event
  have good := (all (fun _ _ => ⟨⟨False,False,False⟩,none⟩)).1
  have inside := FormationTimeline.occurs _ _ _ _ _ (good.1.2 ⟨_,m⟩) v r live
  have ref := CreditMoneyComplete.found (CreditMoneyComplete.raw v) (v.frame.rows ())
  rw [v.frame.same] at ref
  have mx : CreditMoneyComplete.raw v ∈ TransferDelta.active c.bundle xs :=
    List.mem_filter.mpr ⟨inside,decide_eq_true ref⟩
  obtain ⟨resolvedAt,⟨rows,rawRows,every⟩,_⟩ := rev.2 _ mx
  have eq := Except.ok.inj (rawRows.symm.trans readRows)
  subst rows
  obtain ⟨_,support,z,agree⟩ := link v r live
  have safeRow := every w mem
  have test := (validate_iff ..).mpr safeRow
  rcases safeRow with absent | ⟨_,input,_,src,_⟩
  · have impossible := Except.ok.inj (absent.symm.trans rep)
    contradiction
  let a : Assessment (History P) Unit :=
    ⟨⟨c,w,input,(r ()).due,facts,event⟩,v.frame.time,v.frame.time,()⟩
  have admissible : valid a :=
    ⟨rfl,time,⟨ws,readRows,mem⟩,(TransferPriority.inspect_iff ..).mpr resolvedAt,
     (FormationTransfer.ready_iff ..).mpr support,Option.isSome_iff_exists.mpr
       ⟨z,(FormationTransfer.exact _ _ _ _ _ support).mpr agree⟩,src,test,x,rep⟩
  obtain ⟨o,proof⟩ := joint P a admissible
  have linkOf (y : Outcome P) (p : Witness (model P) a y) : connected a y := p.1.1
  have agreed := linkOf o proof
  exact ⟨input,o,admissible,proof,Option.some.inj (Except.ok.inj (agreed.1.symm.trans rep)),
    fun y p => unique a y o (linkOf y p) agreed⟩

end Obligations.Audit.TransferCommon
