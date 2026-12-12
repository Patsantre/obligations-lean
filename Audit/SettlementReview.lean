import Audit.SettlementPaths

namespace Obligations.Audit.SettlementReview
open Consistency Composition SettlementPaths PenaltyConsistency SuretyConsistency
open GuaranteeResponseConsistency.Liability

inductive Record where
  | award (h : CourtHistory) (reading : Penalty.MinimumUnitReading := .bookGap)
  | filed (h : FilingBounds)
  | loss (h : GuaranteeLossConsistency.History)
  | charge (h : Account)

def basis : Record → Basis
  | .award h r => fine h r
  | .filed h => filing h
  | .loss h => bankLoss h
  | .charge h => guarantor h

variable (r : Record) (debt cash : Nat) (a : Date)

def eligible : Bool :=
  if a.knownThrough.before a.cut then false else
  match r with
  | .award h _ => decide (h.findings.review h.accrued.origin = .mayReduce)
  | .filed h => decide (h.lower ≤ h.upper)
  | .loss h =>
    decide (h.loss ≤ h.pockets.total) && match h.established with
      | none => true
      | some x => decide (x.total = h.loss ∧ x.bank ≤ h.pockets.bank ∧
          x.principal ≤ h.pockets.principal ∧ x.surety ≤ h.pockets.surety)
  | .charge _ => true

theorem eligible_iff : eligible r a = true ↔ Valid (basis r) a := by
  cases r with
  | award h reading =>
    change _ ↔ a.knownThrough.before a.cut = false ∧ a.knownThrough.before a.cut = false ∧
      h.findings.review h.accrued.origin = .mayReduce
    cases t : a.knownThrough.before a.cut <;> simp [eligible,t]
  | filed h =>
    change _ ↔ a.knownThrough.before a.cut = false ∧ h.lower ≤ h.upper
    cases t : a.knownThrough.before a.cut <;> simp [eligible,t]
  | loss h =>
    change _ ↔ a.knownThrough.before a.cut = false ∧ h.loss ≤ h.pockets.total ∧
      ∀ v, h.established = some v → GuaranteeLossConsistency.feasible h.pockets h.loss v
    cases t : a.knownThrough.before a.cut <;> cases e : h.established <;>
      simp [eligible,t,e,GuaranteeLossConsistency.feasible]
  | charge h =>
    change _ ↔ a.knownThrough.before a.cut = false ∧ True
    cases t : a.knownThrough.before a.cut <;> simp [eligible,t]

def fits : Bool :=
  match r with
  | .award h reading =>
    CourtAwardCandidates.inside (CourtAwardRange.awards h.accrued.amount h.floor reading) debt
  | .filed h =>
    decide (min h.collectible h.lower ≤ debt ∧ debt ≤ min h.collectible (h.upper+h.concurrent))
  | .loss h =>
    match h.established with
    | some x => decide (debt = x.bank)
    | none => decide (h.loss - (h.pockets.principal+h.pockets.surety) ≤ debt ∧
        debt ≤ min h.loss h.pockets.bank)
  | .charge h => decide ((VariantEnumeration.charge h false).2 = debt ∨
      (VariantEnumeration.charge h true).2 = debt)

theorem fits_iff (valid : Valid (basis r) a) :
    fits r debt = true ↔ Admits (basis r) debt a := by
  cases r with
  | award h reading =>
    exact (CourtAwardCandidates.inside_exact ..).trans (fine_iff debt a h reading valid).symm
  | filed h => exact (decide_eq_true_iff ..).trans (filing_iff debt a h).symm
  | loss h =>
    rw [basis,bank_iff debt a h valid]
    cases e : h.established <;> simp [fits,e]
  | charge h =>
    rw [basis,guarantor_iff]
    simp only [fits,decide_eq_true_eq]
    constructor
    · rintro (x|x); exact ⟨false,x⟩; exact ⟨true,x⟩
    · rintro ⟨b,w⟩; cases b; exact .inl w; exact .inr w

def missing : Bool :=
  match r with
  | .award h reading => decide (h.accrued.amount = 1 ∧ h.floor = 0 ∧ reading = .bookGap)
  | _ => false

theorem missing_excludes (gap : missing r = true) : fits r debt = false := by
  cases r with
  | award h reading =>
    simp [missing] at gap
    simp [fits,CourtAwardRange.awards,CourtAwardCandidates.inside,gap.1,gap.2.1,gap.2.2]
  | _ => contradiction

inductive Verdict where
  | invalid
  | minimumGap
  | excluded
  | posted (credited balance excess : Nat)
  deriving DecidableEq, Repr

def review :=
  if !eligible r a then Verdict.invalid
  else if missing r then .minimumGap
  else if fits r debt then .posted (min cash debt) (debt - min cash debt) (cash - min cash debt)
  else .excluded

theorem search_exact (valid : Valid (basis r) a) :
    fits r debt = run (basis r) debt cash a valid.1 := by
  have eq := (fits_iff r debt a valid).trans (criterion _ _ cash _ valid).symm
  cases h : fits r debt <;> cases k : run (basis r) debt cash a valid.1 <;> simp_all

theorem gap_of_none (x)
    (w : Witness (Paragraphs.instanceAt (basis r).number (basis r).args).model (atCut (basis r) a) x)
    (none : (basis r).value x = Option.none) : missing r = true := by
  cases r with
  | award h reading =>
    change Option Nat at x
    change x = Option.none at none
    subst x
    exact decide_eq_true (show h.accrued.amount = 1 ∧ h.floor = 0 ∧ reading = .bookGap from
      ⟨w.1.1,w.1.2.1,w.1.2.2.1⟩)
  | _ => contradiction

theorem missing_iff (ok : Valid (basis r) a) :
    missing r = true ↔ ¬ ∃ n, Admits (basis r) n a := by
  constructor
  · rintro gap ⟨n,h⟩
    have test := (fits_iff _ _ _ ok).mpr h
    rw [missing_excludes _ _ gap] at test
    contradiction
  · intro no
    let b := basis r
    obtain ⟨x,w⟩ := (Paragraphs.instanceAt b.number b.args).registered.realizable
      (Paragraphs.entry b.number).proved (atCut b a) ok.2
    have none : b.value x = Option.none := by
      cases h : b.value x with
      | none => rfl
      | some v => exact False.elim (no ⟨v,x,w,h⟩)
    exact gap_of_none r a x w none

def combined := RegistryModel.model (uses (basis r) debt cash) (Valid (basis r))

theorem posted_iff (credited balance excess : Nat) :
    review r debt cash a = .posted credited balance excess ↔
      (combined r debt cash).admissible a ∧
      ∃ out, Witness (combined r debt cash) a out ∧
        out.1 .credited = some credited ∧ out.1 .closing = some balance ∧ out.1 .excess = some excess := by
  have resultExists (valid : Valid (basis r) a) :
      fits r debt = true ↔ ∃ out, Witness (combined r debt cash) a out := by
    rw [search_exact r debt cash a valid]
    exact RegistrySearch.check_iff _ _ ids keys (result debt cash)
      (by intro i; cases i <;> decide) (by intro k; cases k <;> decide)
      (SettlementPaths.valid _ _ _ _ valid) (seed _ _ _ _ valid.1) _
  have values (out) (w : Witness (combined r debt cash) a out) : out.1 = result debt cash :=
    unique _ _ _ _ _ ((RegistryModel.witness_iff ..).mp ⟨out.2,w⟩)
  constructor
  · intro run
    unfold review at run
    split at run
    · contradiction
    rename_i input
    simp at input
    split at run
    · contradiction
    split at run
    · rename_i h
      cases run
      have valid := (eligible_iff ..).mp input
      obtain ⟨out,w⟩ := (resultExists valid).mp h
      exact ⟨valid,out,w,by rw [values out w]; exact ⟨rfl,rfl,rfl⟩⟩
    · contradiction
  · rintro ⟨valid,out,w,c,l,e⟩
    have h := (resultExists valid).mpr ⟨out,w⟩
    have known : missing r = false := by
      cases g : missing r with
      | false => rfl
      | true => rw [missing_excludes r debt g] at h; contradiction
    rw [values out w] at c l e
    simp [review,(eligible_iff ..).mpr valid,known,h]
    exact ⟨Option.some.inj c,Option.some.inj l,Option.some.inj e⟩

theorem numeric_joint (ok : Valid (basis r) a) :
    JointlyRealizable (combined r debt cash) ↔ fits r debt = true := by
  rw [combined,SettlementPaths.joint_iff]
  exact ⟨fun all => (fits_iff _ _ _ ok).mpr (all _ ok),
    fun h t valid => (fits_iff _ _ _ valid).mp h⟩

/-- При отсутствии числового решения оставляем открытым размер
и не проводим зачисление. Неизвестная сумма не заменяется нулём. -/
def applications (n : Option Nat) : Topic → App :=
  match n with
  | some value => uses (basis r) value cash
  | none => fun i =>
    {uses (basis r) 0 cash i with applies := fun _ => i = .basis}

def assessmentModel (n : Option Nat) :=
  let m := RegistryModel.model (applications r cash n) (Valid (basis r))
  {m with possible := fun t o => m.possible t o ∧ o.1 .opening = n ∧ (n = none → ∀ k, o.1 k = none)}

def openLedger : Ledger := fun _ => none

theorem open_iff (ok : Valid (basis r) a) :
    JointlyRealizable (assessmentModel r cash none) ↔ missing r = true := by
  constructor
  · intro all
    obtain ⟨o,⟨possible,amount,_⟩,rules⟩ := all a ok
    obtain ⟨x,_,witness,ext⟩ := RegistryModel.projection (applications r cash none)
      (Valid (basis r)) a o ⟨possible,rules⟩ .basis rfl
    have none : (basis r).value x = Option.none := (ext .opening _ rfl).symm.trans amount
    exact gap_of_none r a x witness none
  · intro gap t valid
    let b := basis r
    obtain ⟨x,w⟩ := (Paragraphs.instanceAt b.number b.args).registered.realizable
      (Paragraphs.entry b.number).proved (atCut b t) valid.2
    have none : b.value x = Option.none := by
      cases h : b.value x with
      | none => rfl
      | some v => exact False.elim ((missing_iff r t valid).mp gap ⟨v,x,w,h⟩)
    suffices ∀ i, LocalVariants.accepts (applications r cash Option.none i) t openLedger by
      obtain ⟨locals,h,all⟩ := (RegistryModel.witness_iff _ (Valid (basis r)) _ _).mpr this
      exact ⟨(openLedger,locals),⟨h,rfl,fun _ _ => rfl⟩,all⟩
    intro i active
    change i = .basis at active
    subst i
    refine ⟨x,w,?_⟩
    change ParagraphFields.extendsReport openLedger (openLine (b.value x))
    rw [none]
    intro k v h
    cases k <;> first | contradiction | exact Option.some.inj h

theorem assessed_iff (ok : Valid (basis r) a) :
    JointlyRealizable (assessmentModel r cash (some debt)) ↔ fits r debt = true := by
  rw [← numeric_joint r debt cash a ok]
  constructor
  · intro joint t valid
    obtain ⟨o,⟨possible,_⟩,rules⟩ := joint t valid
    exact ⟨o,possible,rules⟩
  · intro joint t valid
    obtain ⟨o,w⟩ := joint t valid
    have all := (RegistryModel.witness_iff (uses (basis r) debt cash) (Valid (basis r)) t o.1).mp
      ⟨o.2,w⟩
    have eq := unique _ _ _ _ _ all
    exact ⟨o,⟨w.1,by rw [eq]; rfl,by intro h; contradiction⟩,w.2⟩

/-- На всех допустимых срезах сохранён один и тот же вариант решения.
Если возможны несколько сумм, теорема не объявляет одну из них обязательной. -/
theorem uniform (ok : Valid (basis r) a) :
    ∃ choice, JointlyRealizable (assessmentModel r cash choice) ∧
      (choice = none ↔ missing r = true) := by
  by_cases gap : missing r = true
  · exact ⟨none,(open_iff _ _ _ ok).mpr gap,iff_of_true rfl gap⟩
  · obtain ⟨n,h⟩ := Classical.byContradiction fun no => gap ((missing_iff r a ok).mpr no)
    exact ⟨some n,(assessed_iff _ _ _ _ ok).mpr ((fits_iff _ _ _ ok).mpr h),
      iff_of_false (by simp) gap⟩

theorem payment_independent (ok : Valid (basis r) a) (n : Option Nat) (other : Nat) :
    JointlyRealizable (assessmentModel r cash n) ↔
      JointlyRealizable (assessmentModel r other n) := by
  cases n with
  | none => exact (open_iff _ _ _ ok).trans (open_iff _ _ _ ok).symm
  | some value => exact (assessed_iff _ _ _ _ ok).trans (assessed_iff _ _ _ _ ok).symm

/-- Размер исходного долга и локальный вывод об основании фиксируются
до выбора размера платежа. В каждом расчёте рассматривается один платёж. -/
theorem before_payment (ok : Valid (basis r) a) :
    let b := basis r
    ∃ x, Witness (Paragraphs.instanceAt b.number b.args).model (atCut b a) x ∧
      (b.value x = none ↔ missing r = true) ∧
      ∀ paid, JointlyRealizable (assessmentModel r paid (b.value x)) := by
  intro b
  obtain ⟨x,w⟩ := (Paragraphs.instanceAt b.number b.args).registered.realizable
    (Paragraphs.entry b.number).proved (atCut b a) ok.2
  refine ⟨x,w,?_⟩
  cases value : b.value x with
  | some n =>
    have adm : Admits (basis r) n a := ⟨x,w,value⟩
    exact ⟨iff_of_false (by simp) (fun gap => (missing_iff _ _ ok).mp gap ⟨_,adm⟩),
      fun paid => (assessed_iff _ _ paid _ ok).mpr ((fits_iff _ _ _ ok).mpr adm)⟩
  | none =>
    have gap := gap_of_none r a x w value
    exact ⟨iff_of_true rfl gap,fun paid => (open_iff _ paid _ ok).mpr gap⟩

/-- Ранее выбранный локальный исход можно оставить целиком, если его
проекция совпадает с ведомостью. Это существенно для распределения потерь,
где одна и та же доля банка допускает разные доли других участников. -/
theorem retain {I H R K : Type} {V : K → Type} (uses : I → LocalVariants.Use H R K V)
    (domain : Assessment H R → Prop) (t : Assessment H R)
    (out : RegistryModel.Result uses) (w : Witness (RegistryModel.model uses domain) t out)
    (i : I) (active : (uses i).applies t) (x : (RegistryModel.source uses i).Outcome)
    (localOk : Witness (RegistryModel.source uses i).model ((uses i).inputs t) x)
    (same : ParagraphFields.extendsReport out.1 ((uses i).encode x)) :
    ∃ updated, Witness (RegistryModel.model uses domain) t updated ∧
      updated.1 = out.1 ∧ updated.2 i = some x ∧ ∀ j, j ≠ i → updated.2 j = out.2 j := by
  letI := Classical.propDecidable
  let locals : (j : I) → Option (RegistryModel.source uses j).Outcome :=
    fun j => if eq : i = j then eq ▸ some x else out.2 j
  have rest (j) (ne : j ≠ i) : locals j = out.2 j := by simp [locals,Ne.symm ne]
  have atI : locals i = some x := by simp [locals]
  refine ⟨(out.1,locals),⟨?_,?_⟩,rfl,atI,rest⟩
  · intro j
    by_cases h : j = i
    · subst j
      exact ⟨fun _ => ⟨x,atI,localOk.1,same⟩,fun no => False.elim (no active)⟩
    · dsimp only
      rw [rest j h]
      exact w.1 j
  · rintro _ _ _ ⟨j,n,c,f,rfl,rfl,on,rule,rfl⟩
    by_cases h : j = i
    · subst j
      exact ⟨x,atI,localOk.2 n c f rule⟩
    · obtain ⟨y,mem,sat⟩ := w.2 ⟨j,n⟩ ⟨j,c⟩ _ ⟨j,n,c,f,rfl,rfl,on,rule,rfl⟩
      exact ⟨y,(rest _ h).trans mem,sat⟩

def original (n : Option Nat) :
    RegistryModel.Result (applications r cash n) →
      Option (Paragraphs.instanceAt (basis r).number (basis r).args).Outcome :=
  match n with
  | none => fun out => out.2 .basis
  | some _ => fun out => out.2 .basis

theorem preserve_basis (n : Option Nat) (ok : Valid (basis r) a) (x)
    (w : Witness (Paragraphs.instanceAt (basis r).number (basis r).args).model (atCut (basis r) a) x)
    (value : (basis r).value x = n) :
    ∃ out, Witness (assessmentModel r cash n) a out ∧
      original r cash n out = some x ∧ out.1 .opening = n := by
  have joint : JointlyRealizable (assessmentModel r cash n) := by
    cases n with
    | none => exact (open_iff _ _ _ ok).mpr (gap_of_none _ _ _ w value)
    | some m => exact (assessed_iff _ _ _ _ ok).mpr ((fits_iff _ _ _ ok).mpr ⟨x,w,value⟩)
  obtain ⟨out,⟨possible,amount,free⟩,rules⟩ := joint a ok
  cases n <;> (
    have ext : ParagraphFields.extendsReport out.1 (openLine ((basis r).value x)) := by
      rw [value]
      intro k v h
      cases k <;> first | contradiction | exact amount.trans (Option.some.inj h)
    obtain ⟨u,h,same,kept,_⟩ := retain (applications r cash _) (Valid (basis r)) a out
      ⟨possible,rules⟩ .basis (by trivial) x w ext
    refine ⟨u,⟨⟨h.1,by rw [same]; exact amount,by rw [same]; exact free⟩,h.2⟩,kept,by rw [same]; exact amount⟩)

end Obligations.Audit.SettlementReview
