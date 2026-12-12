import Audit.CoverExposure

namespace Obligations.Audit.CoverArchive
open Consistency Composition CoverExposure BalanceHistory DatedObservations
open IndependentGuarantee.BeneficiaryLiability
open Surety (Moment)

inductive Flow where
  | fromPrincipal | fromSurety | toBank | toPrincipal
  deriving DecidableEq

/-- Одна выплата по одному требованию и установленная оценка причинной
связи. Досье не включает самостоятельную ответственность за просрочку. -/
structure History where
  atTime : Moment
  id : Nat
  payment : GuaranteeCoverConsistency.Payment
  attributable : Bool
  payableAnyway : Nat
  archive : File Flow
  evidence : Shares → Nat → Option Shares := fun _ _ => none

def original (h : History) : List SettlementSeries.Receipt := [⟨h.id,h.payment.paid⟩]

def snapshot (h : History) (t : Moment) : Facts :=
  let p := if t.before h.atTime then {h.payment with paid := 0} else h.payment
  let f : Facts := ⟨p,cash h.archive .fromPrincipal t,cash h.archive .fromSurety t,
    if h.attributable then p.paid - h.payableAnyway else 0,
    cash h.archive .toBank t,cash h.archive .toPrincipal t,none⟩
  {f with established := h.evidence (pockets f) f.causal}

def view (a : Assessment History Unit) (t : Moment) : Assessment Facts Unit :=
  ⟨snapshot a.history t,t,a.knownThrough,()⟩

abbrev Output := Moment → Option Result

def parts (t : Moment) : Family.Part History Unit Output :=
  {History := History, Reading := Unit, Rule := Unit ⊕ Unit, Claim := Unit ⊕ Unit,
   Finding := GuaranteeCoverConsistency.Finding ⊕ GuaranteeLossConsistency.Conclusion,
   Outcome := Option Result, inputs := Projection.identity, outcome := fun out => out t,
   applies := fun a => a.cut.before t = false,
   localModel := {
     admissible := fun a => model.admissible (view a t)
     possible := fun a o => ∃ v, o = some v ∧ model.possible (view a t) v
     derives := fun a => model.derives (view a t)
     satisfies := fun o c f => ∃ v, o = some v ∧ model.satisfies v c f
     gap := fun a => model.gap (view a t)}}

def domain (a : Assessment History Unit) :=
  a.knownThrough.before a.cut = false ∧
  DocumentArchive.Valid (original a.history) a.history.archive a.cut ∧
  ∀ t, a.cut.before t = false → Valid (snapshot a.history t)

def stable (a : Assessment History Unit) (out : Output) :=
  (∀ t, a.cut.before t = true → out t = none) ∧
  ∀ s t, loss (snapshot a.history s) = loss (snapshot a.history t) →
    ∀ x y, out s = some x → out t = some y → x.2 = y.2

def timeline := Family.model parts domain stable

variable (a : Assessment History Unit)

theorem atTime (out : Output) (w : Witness timeline a out) (t : Moment)
    (past : a.cut.before t = false) :
    ∃ x, out t = some x ∧ Witness model (view a t) x := by
  have v := ((Family.witness_iff ..).mp w).2 t past
  obtain ⟨x,eq,possible⟩ := v.1
  refine ⟨x,eq,possible,?_⟩
  intro n c f rule
  obtain ⟨y,e,h⟩ := v.2 n c f rule
  cases Option.some.inj (eq.symm.trans e)
  exact h

theorem mono (ok : domain a) (s t : Moment) (past : a.cut.before t = false)
    (le : t.before s = false) (f : Flow) : cash a.history.archive f s ≤ cash a.history.archive f t := by
  have eq := splitCash _ _ f s t (DocumentArchive.prior _ _ _ ok.2.1 _ past) le
  exact eq ▸ Nat.le_add_right _ _

abbrev Seen (a : Assessment History Unit) := {t : Moment // a.cut.before t = false}
def record (t : Seen a) := loss (snapshot a.history t.val)

theorem common (ok : domain a) (r : {v // ∃ t : Seen a, record a t = v}) :
    ∃ x, ∀ t : Seen a, record a t = r.val → Supported (view a t.val) x := by
  let S := {t : Seen a // record a t = r.val}
  obtain ⟨t,h⟩ := r.property
  let left := fun u : S => r.val.loss - restored (snapshot a.history u.val.val)
  obtain ⟨u,best⟩ := Repeated.minimum left ⟨t,h⟩
  have valid := ok.2.2 _ u.val.property
  obtain ⟨x,f,roomU,e⟩ := sufficient _ valid
  refine ⟨x,?_⟩
  intro v hv
  have same := u.property.trans hv.symm
  have eq : record a u.val = record a v := same
  have kept : GuaranteeLossConsistency.model.possible
      ⟨record a v,v.val,a.knownThrough,()⟩ x := by
    rw [← eq]
    exact ⟨f,e⟩
  refine ⟨kept.1,?_,kept.2⟩
  have max := best ⟨v,hv⟩
  have bu : restored (snapshot a.history u.val.val) ≤ r.val.loss :=
    (congrArg GuaranteeLossConsistency.History.loss u.property) ▸ valid.2.2.2.1
  have bv : restored (snapshot a.history v.val) ≤ r.val.loss :=
    (congrArg GuaranteeLossConsistency.History.loss hv) ▸ (ok.2.2 _ v.property).2.2.2.1
  have total : restored (snapshot a.history v.val) ≤ restored (snapshot a.history u.val.val) := by
    dsimp only [left] at max
    omega
  change cash a.history.archive .toBank v.val ≤ x.bank ∧
    cash a.history.archive .toPrincipal v.val ≤ x.principal
  change cash a.history.archive .toBank u.val.val ≤ x.bank ∧
    cash a.history.archive .toPrincipal u.val.val ≤ x.principal at roomU
  cases le : u.val.val.before v.val with
  | false =>
    exact ⟨Nat.le_trans (mono a ok _ _ u.val.property le _) roomU.1,
      Nat.le_trans (mono a ok _ _ u.val.property le _) roomU.2⟩
  | true =>
    have rev : v.val.before u.val.val = false := by simp [Moment.before] at le ⊢; omega
    have bank := mono a ok _ _ v.property rev .toBank
    have principal := mono a ok _ _ v.property rev .toPrincipal
    simp only [restored,snapshot] at total
    omega

abbrev Records (b : Assessment History Unit) := {v // ∃ t : Seen b, record b t = v}
def key (b : Assessment History Unit) (t : Seen b) : Records b := ⟨record b t,t,rfl⟩

theorem assemble (b : Assessment History Unit) (good : domain b) (pick : Records b → Shares)
    (spec : ∀ r, ∀ t : Seen b, record b t = r.val → Supported (view b t.val) (pick r)) :
    ∃ out, Witness timeline b out ∧ ∀ t : Seen b, ∃ c, out t.val = some (c,pick (key b t)) := by
  have one (t : Seen b) : ∃ c, Witness model (view b t.val) (c,pick (key b t)) :=
    (CoverExposure.exact (view b t.val) ⟨le_trans t.property good.1,good.2.2 _ t.property⟩ _).mpr
      (spec (key b t) t rfl)
  obtain ⟨c,w⟩ := Classical.axiomOfChoice one
  let out : Output := fun t => if past : b.cut.before t = false then
    some (c ⟨t,past⟩,pick (key b ⟨t,past⟩)) else none
  refine ⟨out,(Family.witness_iff ..).mpr ⟨⟨?_,?_⟩,?_⟩,fun t => ⟨c t,dif_pos t.property⟩⟩
  · intro t h
    simp [out,h]
  · intro s t same x y hx hy
    dsimp only [out] at hx hy
    split at hx <;> try contradiction
    split at hy <;> try contradiction
    cases Option.some.inj hx
    cases Option.some.inj hy
    apply congrArg pick
    exact Subtype.eq same
  · intro t past
    change b.cut.before t = false at past
    have eq : out t = some (c ⟨t,past⟩,pick (key b ⟨t,past⟩)) := dif_pos past
    exact ⟨⟨_,eq,(w ⟨t,past⟩).1⟩,fun n k f rule => ⟨_,eq,(w ⟨t,past⟩).2 n k f rule⟩⟩

theorem joint : JointlyRealizable timeline := by
  intro b ok
  obtain ⟨pick,spec⟩ := Classical.axiomOfChoice (common b ok)
  obtain ⟨out,w,_⟩ := assemble b ok pick spec
  exact ⟨out,w⟩

/-- Отдельная гипотеза не изменяет сведения о доказанности долей. -/
def Hypothesis := GuaranteeLossConsistency.History → Option Shares

def holds (p : Hypothesis) (out : Output) :=
  ∀ t : Seen a, ∀ x, p (record a t) = some x → ∃ c, out t.val = some (c,x)

theorem conditional (ok : domain a) (p : Hypothesis) :
    (∃ out, Witness timeline a out ∧ holds a p out) ↔
      ∀ t : Seen a, ∀ x, p (record a t) = some x → Supported (view a t.val) x := by
  constructor
  · rintro ⟨out,w,h⟩ t x hx
    obtain ⟨c,eq⟩ := h t x hx
    obtain ⟨v,e,g⟩ := atTime a out w t.val t.property
    cases Option.some.inj (eq.symm.trans e)
    exact (CoverExposure.exact (view a t.val)
      ⟨le_trans t.property ok.1,ok.2.2 _ t.property⟩ x).mp ⟨c,g⟩
  · intro test
    obtain ⟨pick,spec⟩ := Classical.axiomOfChoice (common a ok)
    let use := fun r : Records a => (p r.val).getD (pick r)
    have all (r : Records a) (t : Seen a) (eq : record a t = r.val) :
        Supported (view a t.val) (use r) := by
      dsimp only [use]
      cases h : p r.val with
      | none => exact spec r t eq
      | some x => exact test t x (eq.symm ▸ h)
    obtain ⟨out,w,kept⟩ := assemble a ok use all
    refine ⟨out,w,?_⟩
    intro t x hx
    obtain ⟨c,eq⟩ := kept t
    have e : use (key a t) = x := by simp [use,key,hx]
    exact ⟨c,by rw [eq,e]⟩

theorem domain_iff : domain a ↔
    a.knownThrough.before a.cut = false ∧
    DocumentArchive.Valid (original a.history) a.history.archive a.cut ∧
    ∃ out, Witness timeline a out := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,joint a h⟩
  · rintro ⟨clock,docs,out,w⟩
    refine ⟨clock,docs,?_⟩
    intro t past
    obtain ⟨v,_,h⟩ := atTime a out w t past
    exact necessary _ v h

def valid (h : Facts) :=
  decide (returned h ≤ limit h.payment ∧ h.causal ≤ h.payment.paid ∧
    h.restoredBank ≤ (pockets h).bank ∧ h.restoredPrincipal ≤ (pockets h).principal ∧
    restored h ≤ h.causal) &&
  match h.established with
  | none => true
  | some x => decide (x.total = h.causal ∧ x.bank ≤ (pockets h).bank ∧
      x.principal ≤ (pockets h).principal ∧ x.surety ≤ (pockets h).surety ∧
      h.restoredBank ≤ x.bank ∧ h.restoredPrincipal ≤ x.principal)

theorem valid_iff (h : Facts) : valid h = true ↔ Valid h := by
  cases e : h.established <;> simp [CoverExposure.Valid,valid,room,e,GuaranteeLossConsistency.feasible,and_assoc]

def dates (h : History) := h.atTime :: h.archive.map (fun d => d.claim.atTime)

theorem visible (xs : File Flow) (s t : Moment)
    (same : ∀ d ∈ xs, s.before d.claim.atTime = t.before d.claim.atTime) :
    DocumentArchive.visible xs s = DocumentArchive.visible xs t := by
  unfold DocumentArchive.visible
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    simp only [List.filter,same d (.head _),ih (fun x m => same x (.tail _ m))]

theorem snapshot_eq (h : History) (s t : Moment)
    (same : ∀ d ∈ dates h, s.before d = t.before d) : snapshot h s = snapshot h t := by
  have eq := visible h.archive s t (fun d m =>
    same _ (.tail _ (List.mem_map.mpr ⟨d,m,rfl⟩)))
  simp only [snapshot,cash,DocumentArchive.batch,eq,same _ (.head _)]

def review :=
  !a.knownThrough.before a.cut && DocumentArchive.check (original a.history) a.history.archive a.cut &&
    DatedObservations.check (dates a.history) a.cut (fun t => valid (snapshot a.history t))

theorem review_iff : review a = true ↔ domain a := by
  have stable' (s t) (same : ∀ d ∈ dates a.history, s.before d = t.before d) :
      valid (snapshot a.history s) = true ↔ valid (snapshot a.history t) = true := by
    rw [snapshot_eq _ _ _ same]
  rw [review,Bool.and_eq_true,Bool.and_eq_true,DocumentArchive.check_iff,
    DatedObservations.check_iff _ _ _ stable']
  simp [domain,valid_iff,and_assoc]

def fits (p : Hypothesis) (h : Facts) :=
  match p (loss h) with
  | none => true
  | some x =>
    decide (x.total = h.causal ∧ x.bank ≤ (pockets h).bank ∧
      x.principal ≤ (pockets h).principal ∧ x.surety ≤ (pockets h).surety ∧
      h.restoredBank ≤ x.bank ∧ h.restoredPrincipal ≤ x.principal) &&
    (h.established.isNone || decide (h.established = some x))

theorem fits_iff (p : Hypothesis) (t : Moment) :
    fits p (snapshot a.history t) = true ↔
      ∀ x, p (loss (snapshot a.history t)) = some x → Supported (view a t) x := by
  let h := snapshot a.history t
  change fits p h = true ↔ ∀ x, p (loss h) = some x →
    GuaranteeLossConsistency.feasible (pockets h) h.causal x ∧ room h x ∧
    ∀ y, h.established = some y → y = x
  unfold fits
  cases p (loss h) with
  | none => simp
  | some x =>
    cases h.established <;> simp [room,GuaranteeLossConsistency.feasible,and_assoc]

def test (p : Hypothesis) :=
  review a && DatedObservations.check (dates a.history) a.cut
    (fun t => fits p (snapshot a.history t))

theorem test_iff (p : Hypothesis) :
    test a p = true ↔ domain a ∧ ∃ out, Witness timeline a out ∧ holds a p out := by
  have inv (s t) (same : ∀ d ∈ dates a.history, s.before d = t.before d) :
      fits p (snapshot a.history s) = true ↔ fits p (snapshot a.history t) = true := by
    rw [snapshot_eq _ _ _ same]
  rw [test,Bool.and_eq_true,review_iff,DatedObservations.check_iff _ _ _ inv]
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨ok,(conditional a ok p).mpr (fun t => (fits_iff a p t.val).mp (h _ t.property))⟩
  · rintro ⟨ok,w⟩
    exact ⟨ok,fun t past => (fits_iff a p t).mpr ((conditional a ok p).mp w ⟨t,past⟩)⟩

end Obligations.Audit.CoverArchive
