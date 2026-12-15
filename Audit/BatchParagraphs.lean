import Audit.BatchLiability
import Audit.DatedRegistry
import Audit.LossReview
import Audit.DeliveryParagraphs
import Audit.ReceiptHistory

namespace Obligations.Audit.BatchParagraphs
open Consistency Composition Discharge Damages BatchLiability
open Surety (Moment)
variable {I P : Type} [DecidableEq P]

abbrev Input (P : Type) := Book String P × List (Setoff.Notice P)
structure Outcome (I P : Type) where
  ledger : Setoff.Result P
  views : I → Output P
  losses : I → Loss

inductive Use (I P : Type) where
  | posting
  | bar (n : Setoff.Notice P)
  | interest (i : I) (h : History P)
  | loss (i : I) (c : FullDamagesConsistency.History String P)
  | fault (i : I) (rows : List (Receipt String P)) (c : CreditorFaultConsistency.History String P)

def Valid (q : Query P) (known : Moment) (h : History P) :=
  (DefaultInterestConsistency.model String P).admissible ⟨h,q.cut,known,()⟩

variable (qs : I → Query P) (cut : Moment)

def date : Use I P → Moment
  | .posting | .bar _ => cut
  | .interest i _ | .loss i _ | .fault i _ _ => (qs i).cut

def parts : Use I P → Family.Part (Input P) Unit (Outcome I P)
  | .posting => Family.part (SetoffPostingConsistency.model P) Projection.identity Outcome.ledger
  | .bar n =>
    {Family.part (SetoffAmountConsistency.barredModel P) ⟨fun f => (f.1,n),fun _ => ()⟩
      (fun o : Outcome I P => o.ledger.entries.filter (·.declaration == n.id)) with
      applies := fun a => n ∈ a.history.2 ∧ n.active.limitationExpired.atTime a.knownThrough = some true}
  | .interest i h =>
    {Family.part (DefaultInterestConsistency.model String P) ⟨fun _ => h,fun _ => ()⟩
      (fun o : Outcome I P => (o.views i).2) with
      applies := fun a => Valid (qs i) a.knownThrough h ∧ ∃ l,
        Setoff.evaluate a.history.1 a.history.2 a.knownThrough = .ok l ∧ linked l a.knownThrough (qs i) h}
  | .loss i c =>
    {Family.part (FullDamagesConsistency.model String P (String × Nat)) ⟨fun _ => c,fun _ => ()⟩
      (fun o : Outcome I P => LossReview.position c.entries (o.losses i)) with
      applies := fun a => c.file = (qs i).file ∧
        (FullDamagesConsistency.model String P (String × Nat)).admissible ⟨c,(qs i).cut,a.knownThrough,()⟩}
  | .fault i rows c =>
    {Family.part (CreditorFaultConsistency.model String P) ⟨fun _ => c,fun _ => ()⟩
      (fun o : Outcome I P => (c.basis.power,c.net-(o.losses i).net)) with
      applies := fun a => (qs i).file.entries (qs i).cut a.knownThrough = .ok rows ∧
        LossReview.aligned (qs i).file rows (qs i).cut a.knownThrough c}

def apps : ParagraphSources.Applications (Use I P) (Input P) Unit (Outcome I P) where
  number
    | .posting => ⟨.termination,3⟩
    | .bar _ => ⟨.termination,4⟩
    | .interest .. => ⟨.liability,3⟩
    | .loss .. => ⟨.liability,0⟩
    | .fault .. => ⟨.liability,12⟩
  part := parts qs
  registered := by
    intro k
    cases k with
    | posting | bar => exact .typeArg P (.arg inferInstance .direct)
    | interest | fault => exact .typeArg String (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))
    | loss => exact .typeArg String (.typeArg P (.arg inferInstance (.arg inferInstance (.typeArg (String × Nat) .direct))))

variable (a : Assessment (Input P) Unit) (o : Outcome I P)

def domain := a.cut = cut ∧ ∃ raw book, Setoff.noticeStages a.history.1 a.history.2 a.knownThrough = .ok raw ∧
  Setoff.ReplayedInOrder a.history.1 a.history.2 a.knownThrough (Setoff.byDecision raw) book ∧
  ∀ i, supported book a.knownThrough (qs i)

def evidence (i : I) := ∃ h, linked o.ledger a.knownThrough (qs i) h ∧
  Valid (qs i) a.knownThrough h ∧ o.losses i = h.loss

def possible := Setoff.evaluate a.history.1 a.history.2 a.knownThrough = .ok o.ledger ∧
  ∀ i, o.ledger.book.remaining (qs i).key (qs i).cut a.knownThrough = .ok (o.views i).1 ∧ evidence qs a o i

def model := DatedRegistry.model (apps qs) (date qs cut) (domain qs cut) (possible qs)

theorem admissible : (model qs cut).admissible a ↔ domain qs cut a := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro k use
  cases k with
  | posting =>
    obtain ⟨_,raw,l,plan,steps,_⟩ := h
    exact ⟨l,(Setoff.evaluate_iff_steps ..).mpr ⟨raw,plan,steps⟩⟩
  | bar => exact use.2
  | interest => exact use.1
  | loss => exact use.2
  | fault => exact use.2.2.2.2.1

theorem measured (q : Query P) (known : Moment) (l : Setoff.Result P) (h : History P)
    (link : linked l known q h) (valid : Valid q known h) :
    q.file.entries q.cut known (fun c => c matches .restored _) = .ok h.restored ∧
    q.file.assessLoss h.restored q.cut known = .ok h.loss := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rest,_,_,value⟩ := valid
  rw [← link.1]
  refine ⟨?_,value⟩
  refine Eq.trans ?_ rest
  congr 1

theorem valuation (i : I) (ev : evidence qs a o i) (rows : List (Receipt String P))
    (read : (qs i).file.entries (qs i).cut a.knownThrough = .ok rows) :
    (qs i).file.assessLoss rows (qs i).cut a.knownThrough = .ok (o.losses i) := by
  obtain ⟨h,link,valid,same⟩ := ev
  obtain ⟨rest,value⟩ := measured _ _ _ _ link valid
  rw [ReceiptHistory.selected_from_all _ _ _ _ read rest] at value
  rw [same]
  refine Eq.trans (DeliveryParagraphs.restoration_valuation ..).symm (Eq.trans ?_ value)
  congr 2
  funext r
  cases e : r.credit <;> simp [e]

def canonical := joint a.knownThrough a.history.1 a.history.2 cut qs (o.ledger,o.views) ∧
  ∀ i, evidence qs a o i

theorem exact : Witness (model qs cut) a o ↔ canonical qs cut a o := by
  unfold model
  rw [DatedRegistry.exact,ParagraphSources.Applications.dated_iff]
  constructor
  · rintro ⟨⟨run,every⟩,all⟩
    refine ⟨⟨run,BatchWitness.joint _ _ _ _ _ run,?_⟩,fun i => (every i).2⟩
    intro i
    obtain ⟨balance,h,link,valid,_⟩ := every i
    exact ⟨balance,h,link,valid,all (.interest i h) ⟨valid,_,run,link⟩⟩
  rintro ⟨⟨run,common,answers⟩,ev⟩
  refine ⟨⟨run,fun i => ⟨(answers i).1,ev i⟩⟩,?_⟩
  intro k use
  cases k with
  | posting => exact common.1
  | bar n => exact common.2.2.2.2 n use.1 use.2
  | interest i h =>
    obtain ⟨valid,l,step,link⟩ := use
    have eq : l = o.ledger := Except.ok.inj (step.symm.trans run)
    subst l
    obtain ⟨v,w⟩ := DefaultInterestConsistency.interest_realizable
      ⟨h,(qs i).cut,a.knownThrough,()⟩ valid
    have same := unique o.ledger a.knownThrough (qs i) (o.views i) ((o.views i).1,v)
      (answers i) ⟨(answers i).1,h,link,valid,w⟩
    rw [← show (o.views i).2 = v from congrArg Prod.snd same] at w
    exact w
  | loss i c =>
    have r : c.file.entries (qs i).cut a.knownThrough = .ok c.entries :=
      (FullDamagesConsistency.file_evidence (A := String × Nat) ⟨c,(qs i).cut,a.knownThrough,()⟩ use.2).2
    rw [use.1] at r
    exact LossReview.legacy _ _ _ _ _ r (valuation qs a o i (ev i) _ r) c use.1 use.2
  | fault i rows c =>
    exact (LossReview.credit _ _ _ _ _ (valuation qs a o i (ev i) rows use.1) c use.2).1

theorem extend (l : Setoff.Result P) (v : I → Output P)
    (ok : joint a.knownThrough a.history.1 a.history.2 cut qs (l,v)) :
    ∃ losses, Witness (model qs cut) a ⟨l,v,losses⟩ := by
  refine ⟨fun i => (Classical.choose (ok.2.2 i).2).loss,(exact ..).mpr ⟨ok,?_⟩⟩
  intro i
  have h := Classical.choose_spec (ok.2.2 i).2
  exact ⟨_,h.1,h.2.1,rfl⟩

theorem realizable : JointlyRealizable (model qs cut) := by
  intro x valid
  obtain ⟨⟨l,v⟩,ok⟩ := (criterion x.knownThrough x.history.1 x.history.2 cut qs).mp
    ((admissible qs cut x).mp valid).2
  obtain ⟨losses,w⟩ := extend qs cut x l v ok
  exact ⟨_,w⟩

theorem determined (p : Outcome I P) (x : Witness (model qs cut) a o)
    (y : Witness (model qs cut) a p) : o = p := by
  obtain ⟨j,e⟩ := (exact ..).mp x
  obtain ⟨k,f⟩ := (exact ..).mp y
  have same := BatchLiability.determined _ _ _ _ _ _ _ j k
  have losses : o.losses = p.losses := by
    funext i
    obtain ⟨h,b,v,r⟩ := e i
    obtain ⟨g,c,w,s⟩ := f i
    obtain ⟨u,m⟩ := measured _ _ _ _ b v
    obtain ⟨t,n⟩ := measured _ _ _ _ c w
    rw [Except.ok.inj (u.symm.trans t)] at m
    exact r.trans ((Except.ok.inj (m.symm.trans n)).trans s.symm)
  cases o
  cases p
  cases Prod.mk.inj same with
  | intro h k => cases h; cases k; cases losses; rfl

end Obligations.Audit.BatchParagraphs
