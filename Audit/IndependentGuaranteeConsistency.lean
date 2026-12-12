import Obligations.GuaranteeVariation
import Obligations.Consistency

namespace Obligations.Audit.IndependentGuaranteeConsistency
open IndependentGuarantee Consistency

/-- Только показатели действующей на выбранную дату ветви формулы. -/
def sources (day : Nat) : Quantity K → List K
  | .fixed _ => []
  | .observed key => [key]
  | .add a b | .subtract a b => sources day a ++ sources day b
  | .atMost _ a => sources day a
  | .fromDay start a b => if day < start then sources day a else sources day b

private theorem inAppend (k : K) (a b : List K) : k ∈ a ++ b ↔ k ∈ a ∨ k ∈ b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.cons_append,List.mem_cons,ih,or_assoc]

theorem quantity_agrees (q : Quantity K) (day : Nat) (one two : K → Nat → Option Nat)
    (agree : ∀ k ∈ sources day q, one k day = two k day) :
    q.eval one day = q.eval two day := by
  induction q with
  | fixed _ => rfl
  | observed k => exact agree k (by simp [sources])
  | add a b ia ib | subtract a b ia ib =>
    simp only [Quantity.eval, ia (fun k hk => agree k (by simp [sources,inAppend,hk])),
      ib (fun k hk => agree k (by simp [sources,inAppend,hk]))]
  | atMost cap a ih => simp only [Quantity.eval, ih agree]
  | fromDay start a b ia ib =>
    by_cases h : day < start <;> simp [Quantity.eval,sources,h] at agree ⊢
    · exact ia agree
    · exact ib agree

theorem quantity_known (q : Quantity K) (day : Nat) (read : K → Nat → Option Nat) :
    (q.eval read day).isSome = true ↔ ∀ k ∈ sources day q, (read k day).isSome = true := by
  induction q with
  | fixed _ | observed _ => simp [Quantity.eval,sources]
  | add a b ia ib | subtract a b ia ib =>
    simp only [sources,inAppend]
    rw [show (∀ k, k ∈ sources day a ∨ k ∈ sources day b → (read k day).isSome = true) ↔
        (∀ k ∈ sources day a, (read k day).isSome = true) ∧
        (∀ k ∈ sources day b, (read k day).isSome = true) from
      ⟨fun h => ⟨fun k hk => h k (.inl hk),fun k hk => h k (.inr hk)⟩,
       fun ⟨ha,hb⟩ k hk => hk.elim (ha k) (hb k)⟩, ← ia, ← ib]
    cases ha : a.eval read day <;> cases hb : b.eval read day <;> simp [Quantity.eval,ha,hb]
  | atMost cap a ih =>
    rw [show sources day (.atMost cap a) = sources day a from rfl, ← ih]
    cases h : a.eval read day <;> simp [Quantity.eval,h]
  | fromDay start a b ia ib =>
    by_cases h : day < start <;> simp [Quantity.eval,sources,h,ia,ib]

/-- После установления действующего предела, при известных прежних выплатах
и выполненных условиях предъявления каждая часть требования ограничена
как общим остатком, так и остатком именно этого предъявления. -/
theorem admissible_portion (limit paid same requested part : Nat) :
    part ≤ (netExposure limit paid same requested).onDemand ↔
      part ≤ limit - paid ∧ part ≤ requested - same := by
  simp only [netExposure]
  omega

theorem quantity_and_exposure (q : Quantity K) (day : Nat) (one two : K → Nat → Option Nat)
    (agree : ∀ k ∈ sources day q, one k day = two k day)
    (paid same requested : Nat) (known : ∀ k ∈ sources day q, (one k day).isSome = true) :
    ∃ limit, q.eval one day = some limit ∧ q.eval two day = some limit ∧
      ∀ part, part ≤ (netExposure limit paid same requested).onDemand ↔
        part ≤ limit - paid ∧ part ≤ requested - same := by
  have present := (quantity_known q day one).mpr known
  have equal := quantity_agrees q day one two agree
  cases result : q.eval one day with
  | none => rw [result] at present; contradiction
  | some limit => exact ⟨limit,rfl,equal.symm.trans result,admissible_portion _ _ _ _⟩

variable [DecidableEq K] [DecidableEq P]

theorem claim_observations (g : Terms K P) (c : Case K P) (q : Demand K P) (day : Nat)
    (read : K → Nat → Option Nat)
    (agree : ∀ t k, k ∈ sources t g.quantity → read k t = c.observed k t) :
    g.claim {c with observed := read} q day = g.claim c q day := by
  have limits (t : Nat) := quantity_agrees g.quantity t read c.observed (agree t)
  simp only [Terms.claim, Terms.exposure, Terms.exposureWithHistory, limits]
  rfl

structure History (K P : Type) where
  terms : Terms K P
  facts : Case K P
  demand : Demand K P

structure RecordView (K P : Type) where
  references : List K
  observed : K → Nat → Option Nat
  evidence : Demand K P → Nat → K → Option Bool

private def agrees (h : History K P) (day : Nat) (v : RecordView K P) : Prop :=
  (∀ t k, k ∈ sources t h.terms.quantity → v.observed k t = h.facts.observed k t) ∧
  ∀ k ∈ h.terms.requiredFacts, v.evidence h.demand day k = h.facts.satisfies h.demand day k

abbrev ClaimResult (K P : Type) := Except Issue (Option (Obligation P (Transfer K)))

inductive Finding (K P : Type) where
  | claim (result : ClaimResult K P)
  | limit (amount : Option Nat)
  | missingSource

private def viewed (h : History K P) (day : Nat) (v : RecordView K P) :=
  ({h.terms with relatedAgreements := v.references}).claim
    {h.facts with observed := v.observed, satisfies := v.evidence} h.demand day

def guaranteeModel : Model (History K P) Unit (RecordView K P) Unit (Finding K P)
    (Option Nat × ClaimResult K P) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := let h := a.history
    o.1 = h.terms.quantity.eval h.facts.observed a.cut.day ∧
    o.2 = h.terms.claim h.facts h.demand a.cut.day
  derives a v _ f := let h := a.history
    agrees h a.cut.day v ∧ match f with
      | .claim result => result = viewed h a.cut.day v
      | .limit amount => amount = h.terms.quantity.eval v.observed a.cut.day
      | .missingSource => ∃ k ∈ sources a.cut.day h.terms.quantity, v.observed k a.cut.day = none
  satisfies o _ f := match f with
    | .claim r => r = o.2
    | .limit n => n = o.1
    | .missingSource => o.1 = none
  gap _ _ := False

theorem guarantee_realizable : JointlyRealizable (guaranteeModel (K := K) (P := P)) := by
  intro a _
  let h := a.history
  let day := a.cut.day
  refine ⟨(_, _),⟨rfl,rfl⟩,?_⟩
  intro v _ finding rule
  obtain ⟨⟨read,evidence⟩,conclusion⟩ := rule
  cases finding with
  | claim r =>
    change r = h.terms.claim h.facts h.demand day
    apply Eq.trans conclusion
    unfold viewed
    rw [Independence.referencesAlone]
    let c := {h.facts with observed := v.observed}
    change h.terms.claim {c with satisfies := v.evidence} h.demand day = _
    rw [Independence.onlyNamedEvidence _ c _ _ _ evidence]
    exact claim_observations _ _ _ _ _ read
  | limit n => exact conclusion.trans (quantity_agrees _ _ _ _ (read day))
  | missingSource =>
    obtain ⟨k,hk,absent⟩ := conclusion
    have missing := (read day k hk).symm.trans absent
    cases value : h.terms.quantity.eval h.facts.observed day with
    | none => rfl
    | some n =>
      have known := (quantity_known h.terms.quantity day h.facts.observed).mp (by simp [value]) k hk
      rw [missing] at known
      contradiction

theorem guarantee_compatible : Compatible (guaranteeModel (K := K) (P := P)) :=
  joint_implies_compatible _ guarantee_realizable

open Variation

private def counts (a : Approval K) (r : Effective K) (t known : Moment) : Bool :=
  a.id = r.id && byTime a.atTime known && (byTime a.atTime t || a.coversEarlierPayments)

private def approvedAt (s : State K P) (r : Effective K) (t known : Moment) : Bool :=
  s.principalAssents.any (fun a => counts a r t known)

/-- Если принципал одобрил все действующие редакции к рассматриваемому
платежу, обе истории условий совпадают после учёта текущего бенефициара.
Порядок изменений и прекращение в результате отзыва сохраняются. -/
theorem approved_revisions (s : State K P) (t known : Moment)
    (allApproved : ∀ r ∈ s.revisions, byTime r.atTime t = true →
      ∃ a ∈ s.principalAssents, counts a r t known = true) :
    (s.internal t known).map (fun g => {g with beneficiary := s.holderAt t}) = s.external t := by
  let applyChange := fun (current : Option (Terms K P)) (r : Effective K) =>
    current.bind (fun g => r.change.apply g)
  have fold (rs : List (Effective K)) (init : Option (Terms K P))
      (approved : ∀ r ∈ rs, byTime r.atTime t = true → approvedAt s r t known = true) :
      ((rs.filter (fun r => byTime r.atTime t && approvedAt s r t known)).foldl applyChange init) =
        rs.foldl (fun g r => if byTime r.atTime t then applyChange g r else g) init := by
    induction rs generalizing init with
    | nil => rfl
    | cons r rs ih =>
      have tail := fun x (hx : x ∈ rs) => approved x (by simp [hx])
      cases atCut : byTime r.atTime t with
      | false => simpa [List.filter,atCut] using ih init tail
      | true =>
        have ok := approved r (by simp) atCut
        simpa [List.filter,atCut,ok] using ih (applyChange init r) tail
  have eq := fold s.revisions (some s.initial) (fun r hr ht => List.any_eq_true.mpr (allApproved r hr ht))
  exact congrArg (Option.map (fun g : Terms K P => ({g with beneficiary := s.holderAt t} : Terms K P))) eq

inductive RevisionFinding (K P : Type) where
  | externalTerms (v : Option (Terms K P))
  | internalTerms (v : Option (Terms K P))
  | allApproved

def revisionModel : Model (State K P) Unit (List (Approval K)) Unit (RevisionFinding K P)
    (Option (Terms K P) × Option (Terms K P)) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := o.1 = a.history.external a.cut ∧ o.2 = a.history.internal a.cut a.knownThrough
  derives a approvals _ f := let s := a.history
    match f with
    | .externalTerms v => v = ({s with principalAssents := approvals}).external a.cut
    | .internalTerms v => s.principalAssents = [] ∧ v = some s.initial
    | .allApproved => ∀ r ∈ s.revisions, byTime r.atTime a.cut = true →
        ∃ b ∈ s.principalAssents, counts b r a.cut a.knownThrough = true
  satisfies o _ f := match f with
    | .externalTerms v => v = o.1
    | .internalTerms v => v = o.2
    | .allApproved => ∀ p : P, o.1.map (fun g => {g with beneficiary := p}) =
        o.2.map (fun g => {g with beneficiary := p})
  gap _ _ := False

theorem revision_realizable : JointlyRealizable (revisionModel (K := K) (P := P)) := by
  intro a _
  refine ⟨(_, _),⟨rfl,rfl⟩,?_⟩
  intro approvals _ f rule
  cases f with
  | externalTerms v => exact rule
  | internalTerms v => exact rule.2.trans (noPrincipalAssent _ _ _ rule.1).symm
  | allApproved =>
    change ∀ p : P, _ = _
    intro p
    have eq := approved_revisions a.history a.cut a.knownThrough rule
    let holder := fun g : Terms K P => ({g with beneficiary := p} : Terms K P)
    change (a.history.external a.cut).map holder = (a.history.internal a.cut a.knownThrough).map holder
    rw [← eq]
    cases a.history.internal a.cut a.knownThrough <;> rfl

theorem revision_compatible : Compatible (revisionModel (K := K) (P := P)) :=
  joint_implies_compatible _ revision_realizable

namespace Assignment
open Cession

private theorem inReverse (x : α) (xs : List α) : x ∈ xs.reverse ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [List.reverse_cons,inAppend,ih,List.mem_cons,or_comm]

structure File (K P : Type) where
  terms : Terms K P
  deal : Deal K P
  main : MainHistory K P
  holder : P

private def pairedInFile (h : File K P) (t : Moment) : Prop :=
  ∃ m ∈ h.main.moves, m.right = h.terms.secured ∧ m.debtor = h.terms.principal ∧
    m.effective = t ∧ m.fromParty = h.deal.fromParty ∧ m.toParty = h.deal.toParty

private theorem paired_iff (h : File K P) (t : Moment) (title : Title K P)
    (ok : h.main.atTime h.terms t = .ok title) :
    h.deal.paired title t = true ↔ pairedInFile h t := by
  have self : t.before t = false := by simp [Surety.Moment.before]
  simp only [Deal.paired,List.any_eq_true,h.main.acceptedMoves _ _ _ ok,inReverse,List.mem_filter,
    Move.inScope,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true,pairedInFile]
  constructor
  · intro ⟨m,⟨mem,⟨⟨right,debtor⟩,_⟩⟩,⟨time,one⟩,two⟩
    exact ⟨m,mem,right,debtor,time,one,two⟩
  · intro ⟨m,mem,right,debtor,time,one,two⟩
    exact ⟨m,⟨mem,⟨⟨right,debtor⟩,by simp [time,self]⟩⟩,⟨time,one⟩,two⟩

private def eligible (h : File K P) (t : Moment) (c : AssignmentClause) : Prop :=
  pairedInFile h t ∧
    (c = .withoutConsent ∨ (c = .withConsent ∧ h.deal.hasConsent h.terms.guarantor t = true))

private def ordinary (h : File K P) : Prop :=
  h.deal.instrument = h.terms.id ∧ h.deal.fromParty = h.holder ∧
  h.deal.fromParty ≠ h.deal.toParty ∧ h.deal.toParty ≠ h.terms.guarantor ∧
  h.deal.toParty ≠ h.terms.principal

theorem transfer_iff (h : File K P) (t : Moment) (c : AssignmentClause) (valid : ordinary h)
    (title : Title K P) (ok : h.main.atTime h.terms t = .ok title) :
    h.deal.assess h.terms c h.holder h.main t = .ok .transferred ↔ eligible h t c := by
  obtain ⟨instrument,holder,distinct,bank,principal⟩ := valid
  unfold eligible
  rw [← paired_iff h t title ok]
  cases c <;> cases paired : h.deal.paired title t <;>
    cases consent : h.deal.hasConsent h.terms.guarantor t <;> cases conditional : h.deal.conditionalOnPermission <;>
    simp [Deal.assess,Deal.underClause,instrument,holder,distinct,bank,principal,ok,paired,consent,conditional] at * <;> simp_all

inductive Result where
  | assessment (value : Except Cession.Issue Cession.Finding)
  | transfer | noTransferProven

def model : Model (File K P) AssignmentClause Unit Unit Result (Except Cession.Issue Cession.Finding) where
  admissible a := ordinary a.history ∧ ∃ title, a.history.main.atTime a.history.terms a.cut = .ok title
  possible a o := (o = .ok .transferred ↔ eligible a.history a.cut a.reading)
  derives a _ _ f := let h := a.history
    match f with
    | .assessment v => v = h.deal.assess h.terms a.reading h.holder h.main a.cut
    | .transfer => eligible h a.cut a.reading
    | .noTransferProven => ¬ eligible h a.cut a.reading
  satisfies o _ f := match f with
    | .assessment v => v = o
    | .transfer => o = .ok .transferred
    | .noTransferProven => o ≠ .ok .transferred
  gap a _ := let h := a.history
    h.deal.assess h.terms a.reading h.holder h.main a.cut = .error .contestedEffect

theorem assignment_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a ⟨valid,title,ok⟩
  have iff := transfer_iff _ _ a.reading valid title ok
  refine ⟨_,iff,?_⟩
  intro _ _ f rule
  cases f with
  | assessment v => exact rule
  | transfer => exact iff.mpr rule
  | noTransferProven => exact fun ok => rule (iff.mp ok)

theorem assignment_compatible : Compatible (model (K := K) (P := P)) :=
  joint_implies_compatible _ assignment_realizable

end Assignment

end Obligations.Audit.IndependentGuaranteeConsistency
