import Audit.EpisodeSource

namespace Obligations.Audit.EpisodeParagraphs
open Consistency Composition Damages PerformanceActors EpisodeSource
open AwardArchive (Request)
open Repeated.AwardsLedger (Snapshot view)
open PenaltyConsistency (CourtHistory)
open ParagraphSources.Applications (dated_iff)

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (d : Source K P) (r : Request) (f : File K P)

abbrev Member := {x // x ∈ acts d}
abbrev Evidence := Penalty.Liability × (Member d → Attribution K P)

def number : Option (Member d) → Paragraphs.Paragraph
  | none => ⟨.liability,9⟩
  | some x => match x.val.service.role with
    | .employee => ⟨.liability,10⟩
    | .thirdParty _ => ⟨.liability,11⟩

def parts : Option (Member d) → Family.Part CourtHistory Penalty.MinimumUnitReading (Evidence d)
  | none => Family.part (ResponsibilityConsistency.model K P)
      ⟨fun _ => history d r f,fun _ => ()⟩ Prod.fst
  | some x => Family.part (PerformerConsistency.model K P)
      ⟨fun _ => ⟨x.val,ActorEvidence.direct x.val r.known⟩,fun _ => ()⟩ (fun o => o.2 x)

def apps : ParagraphSources.Applications (Option (Member d)) CourtHistory Penalty.MinimumUnitReading (Evidence d) where
  number := number d
  part := parts d r f
  registered := by
    intro k
    cases k with
    | none => exact .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))
    | some x =>
      unfold number
      simp only
      cases x.val.service.role <;>
        exact .typeArg K (.typeArg P (.arg inferInstance (.arg inferInstance .direct)))

def domain (a : Assessment CourtHistory Penalty.MinimumUnitReading) :=
  a.cut = r.cut ∧ a.knownThrough = r.known ∧ Qualified d r f (liability d r)

def possible (_ : Assessment CourtHistory Penalty.MinimumUnitReading) (o : Evidence d) :=
  (∀ x, x.val.resolve r.cut r.known = .ok (some (o.2 x)) ∧ (o.2 x).claim = d.claim.ref) ∧
  (AwardArchive.atDate f r).actionable (some ⟨d.claim.ref,.episode o.1⟩) r.cut r.known = gate K o.1 ∧
  (tariff d r).incident.responsibleOn d.claim.ref.occurred.day = o.1 ∧
  (interest d r).account.incident.responsibleOn d.claim.ref.occurred.day = o.1

def model := (apps d r f).dated (fun _ => r.cut) (domain d r f) (possible d r f)

variable (a : Assessment CourtHistory Penalty.MinimumUnitReading)

theorem ready (ok : domain d r f a) : (model d r f).admissible a := by
  obtain ⟨cut,known,valid⟩ := ok
  refine ⟨⟨cut,known,valid⟩,?_⟩
  cases a
  dsimp only at known
  subst_vars
  intro k _
  cases k with
  | none => exact EpisodeSource.ready _ _ _ _ valid
  | some x =>
    obtain ⟨_,_,role,out,read,_⟩ := valid.actors x.val x.property
    exact ActorEvidence.admissible _ _ _ _ role read

theorem realizable : JointlyRealizable (model d r f) := by
  intro a adm
  obtain ⟨⟨cut,known,valid⟩,_⟩ := adm
  have found (x : Member d) : ∃ out, x.val.resolve r.cut r.known = .ok (some out) ∧ out.claim = d.claim.ref :=
    (valid.actors x.val x.property).2.2.2
  let result := fun x => (found x).choose
  refine ⟨(liability d r,result),(dated_iff ..).mpr ⟨⟨fun x => (found x).choose_spec,effects _ _ _ _ valid⟩,?_⟩⟩
  cases a
  dsimp only at known
  subst_vars
  intro k _
  cases k with
  | none => exact responsibility _ _ _ _ valid
  | some x =>
    exact ActorEvidence.witness _ _ _ _ (valid.actors x.val x.property).2.2.1 (found x).choose_spec.1

variable (s : Snapshot K P) (rows : List (Receipt K P)) (price : DefaultInterest.Priced)
  (n z : Nat)

def link := ResidualArchive.Linked d.hearing (tariff d r) f r s rows

theorem liable (status : Penalty.Liability) (ok : Qualified d r f status)
    (loaded : link d r f s rows) : status = .liable := by
  have law : (tariff d r).incident.responsibleOn d.hearing.ref.occurred.day = .liable :=
    ((CourtAwardEvidence.facts_exact ..).mp loaded.facts).1.2.2
  rw [ok.identity.2.1,(effects _ _ _ _ ok).2.1] at law
  exact law

theorem rejected (status : Penalty.Liability) (ok : Qualified d r f status)
    (other : status ≠ .liable) :
    ¬ ∃ pair, ResidualArchive.load d.hearing (tariff d r) f r = .ok pair := by
  rintro ⟨⟨snap,xs⟩,read⟩
  exact other (liable d r f snap xs status ok (ResidualArchive.loaded _ _ _ _ _ _ read))

def loss := LossParagraphs.model d.hearing (tariff d r) f r s rows (interest d r) price n z

def agree (_ : Assessment CourtHistory Penalty.MinimumUnitReading)
    (u : MeasuredSanctions.Result K P × Loss × Nat) (o : Evidence d) :=
  o.1 = .liable ∧ (∀ x, (o.2 x).claim = s.ledger.file.ref) ∧
  s.ledger.file.actionable (some ⟨d.claim.ref,.episode o.1⟩) s.cut s.known = .ok true ∧
  ResidualInterest.balances (view d.hearing s) s.ledger.file (interest d r) n =
    .ok (u.1.journal rows) ∧
  u.2.1 = s.ledger.loss

def joint := Composition.model (loss d r f s rows price n z) (model d r f)
  Projection.identity Projection.identity (agree d r s rows n)

theorem agree_on (old : (loss d r f s rows price n z).admissible a)
    (actors : (model d r f).admissible a) (u o)
    (w : Witness (loss d r f s rows price n z) a u) (v : Witness (model d r f) a o) :
    agree d r s rows n a u o := by
  have previous := (LossParagraphs.same_domain ..).mp old
  have loaded : link d r f s rows := previous.1.1.2.1
  have ok : Qualified d r f (liability d r) := actors.1.2.2
  obtain ⟨details,_⟩ := (dated_iff ..).mp v
  have status : o.1 = .liable := details.2.2.1.symm.trans
    ((onset d r d.tariff.incident).trans (liable _ _ _ _ _ _ ok loaded))
  obtain ⟨mw,_,agreement⟩ := (ParagraphSources.Applications.joined_iff ..).mp w
  refine ⟨status,?_,?_,((dated_iff ..).mp mw).1.2.1,agreement.1⟩
  · intro x
    rw [loaded.history]
    exact (details.1 x).2.trans (file_identity _ _ _ _ ok).1.symm
  · rw [loaded.history,loaded.cut,loaded.known,details.2.1,status]
    rfl

theorem joint_realizable : JointlyRealizable (joint d r f s rows price n z) := by
  intro a valid
  obtain ⟨u,w⟩ := LossParagraphs.realizable _ _ _ _ _ _ _ _ _ _ a valid.1
  obtain ⟨o,v⟩ := realizable d r f a valid.2
  exact ⟨(u,o),(Composition.witness_iff ..).mpr ⟨w,v,agree_on _ _ _ _ _ _ _ _ _ valid.1 valid.2 u o w v⟩⟩

variable (limits : SanctionDates.Limits)

def Verified : Option Nat → Prop
  | none =>
    let atCut := (view d.hearing s).assessment
    LossParagraphs.Verified d.hearing (tariff d r) f r s rows (interest d r) price limits none ∧
    (model d r f).admissible atCut ∧ ∃ o, Witness (model d r f) atCut o ∧ o.1 = .liable
  | some amount => ∃ damage,
    let m := joint d r f s rows price amount damage
    let atCut := (view d.hearing s).assessment
    m.admissible atCut ∧ ∃ o, Witness m atCut o ∧
      SanctionDates.fits r.observed limits (o.1.1.journal rows)

theorem verified_iff (ok : Qualified d r f (liability d r)) (loaded : link d r f s rows)
    (x : Option Nat) :
    Verified d r f s rows price limits x ↔
      LossParagraphs.Verified d.hearing (tariff d r) f r s rows (interest d r) price limits x := by
  have adm := ready d r f (view d.hearing s).assessment ⟨loaded.cut,loaded.known,ok⟩
  obtain ⟨o,v⟩ := realizable _ _ _ _ adm
  cases x with
  | none =>
    have facts := ((dated_iff ..).mp v).1
    have status : o.1 = .liable := facts.2.2.1.symm.trans
      ((onset d r d.tariff.incident).trans (liable _ _ _ _ _ _ ok loaded))
    exact ⟨And.left,fun w => ⟨w,adm,o,v,status⟩⟩
  | some amount =>
    constructor
    · rintro ⟨b,valid,p,w,fit⟩
      exact ⟨b,valid.1,p.1,((Composition.witness_iff ..).mp w).1,fit⟩
    · rintro ⟨b,valid,u,w,fit⟩
      refine ⟨b,⟨valid,adm⟩,(u,o),(Composition.witness_iff ..).mpr ⟨w,v,?_⟩,fit⟩
      exact agree_on d r f _ _ _ _ _ _ valid adm u o w v

end Obligations.Audit.EpisodeParagraphs
