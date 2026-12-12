import Audit.GuaranteePaths

namespace Obligations.Audit.RegistryModel
open Consistency ParagraphFields Paragraphs LocalVariants RegistryPaths BinaryReports

variable {H R K I : Type} {V : K → Type} (uses : I → Use H R K V)
  (domain : Assessment H R → Prop)

abbrev source (i : I) := instanceAt (uses i).number (uses i).args
abbrev Claim := (i : I) × (source uses i).Claim
abbrev Rule := (i : I) × (source uses i).Rule
abbrev Result := Outcome K V × ((i : I) → Option (source uses i).Outcome)

/-- Каждое активное применение сохраняет весь локальный исход. На общих
полях он согласован с одной ведомостью. Неактивное применение не даёт
ответа, а пробел активного определяется самой моделью источника. -/
def model : Model H R (Rule uses) (Claim uses) (Result uses → Prop) (Result uses) where
  admissible := domain
  possible a out := ∀ i,
    ((uses i).applies a → ∃ x, out.2 i = some x ∧
      (source uses i).model.possible ((uses i).inputs a) x ∧ extendsReport out.1 ((uses i).encode x)) ∧
    (¬ (uses i).applies a → out.2 i = none)
  derives a rule claim pred := ∃ i n c f, rule = ⟨i,n⟩ ∧ claim = ⟨i,c⟩ ∧
    (uses i).applies a ∧ (source uses i).model.derives ((uses i).inputs a) n c f ∧
    pred = fun out => ∃ x, out.2 i = some x ∧ (source uses i).model.satisfies x c f
  satisfies out _ pred := pred out
  gap a claim := (uses claim.1).applies a ∧
    (source uses claim.1).model.gap ((uses claim.1).inputs a) claim.2

variable (a : Assessment H R)

theorem gap_iff (i : I) (c : (source uses i).Claim) :
    (model uses domain).gap a ⟨i,c⟩ ↔
      (uses i).applies a ∧ (source uses i).model.gap ((uses i).inputs a) c := Iff.rfl

theorem projection (out : Result uses) (w : Composition.Witness (model uses domain) a out)
    (i : I) (active : (uses i).applies a) :
    ∃ x, out.2 i = some x ∧ Composition.Witness (source uses i).model ((uses i).inputs a) x ∧
      extendsReport out.1 ((uses i).encode x) := by
  obtain ⟨x,eq,possible,ext⟩ := (w.1 i).1 active
  refine ⟨x,eq,⟨possible,?_⟩,ext⟩
  intro n c f rule
  obtain ⟨y,h,sat⟩ := w.2 ⟨i,n⟩ ⟨i,c⟩ _ ⟨i,n,c,f,rfl,rfl,active,rule,rfl⟩
  cases Option.some.inj (eq.symm.trans h)
  exact sat

theorem witness_iff (o : Outcome K V) :
    (∃ locals, Composition.Witness (model uses domain) a (o,locals)) ↔
      ∀ i, accepts (uses i) a o := by
  constructor
  · rintro ⟨locals,w⟩ i active
    obtain ⟨x,_,h,e⟩ := projection _ _ _ _ w i active
    exact ⟨x,h,e⟩
  · intro all
    letI := Classical.propDecidable
    let locals : (i : I) → Option (source uses i).Outcome :=
      fun i => if h : (uses i).applies a then some (all i h).choose else none
    refine ⟨locals,?_,?_⟩
    · intro i
      exact ⟨fun h => ⟨_,by simp only [locals,dif_pos h],(all i h).choose_spec.1.1,
        (all i h).choose_spec.2⟩,fun h => by simp [locals,h]⟩
    · rintro _ _ _ ⟨i,n,c,f,rfl,rfl,active,rule,rfl⟩
      exact ⟨_,by simp only [locals,dif_pos active],(all i active).choose_spec.1.2 n c f rule⟩

theorem joint_iff : JointlyRealizable (model uses domain) ↔
    ∀ a, domain a → ∃ o, ∀ i, accepts (uses i) a o := by
  constructor
  · intro joint a valid
    obtain ⟨⟨o,locals⟩,w⟩ := joint a valid
    exact ⟨o,(witness_iff ..).mp ⟨locals,w⟩⟩
  · intro all a valid
    obtain ⟨o,h⟩ := all a valid
    obtain ⟨locals,w⟩ := (witness_iff uses domain a o).mpr h
    exact ⟨(o,locals),w⟩

theorem conflict_iff (fallback : Outcome K V)
    (valid : ∀ a, domain a → ∀ i, validUse (uses i) a)
    (options : Assessment H R → I → List (Pair K V))
    (ok : ∀ a, domain a → ∀ i, Menu (uses i) a (options a i)) :
    ¬ JointlyRealizable (model uses domain) ↔
      ∃ a, domain a ∧ ∃ ids, Refuted (options a) ids := by
  rw [joint_iff]
  constructor
  · intro bad
    exact Classical.byContradiction fun no => bad fun a h =>
      Classical.byContradiction fun fail => no
        ⟨a,h,(finite_refutation a uses fallback _ (valid a h) (ok a h)).mp fail⟩
  · rintro ⟨a,h,bad⟩ all
    exact (finite_refutation a uses fallback _ (valid a h) (ok a h)).mpr bad (all a h)

/-- Для опровержения достаточно одного допустимого дела и конечного
набора применений. Ветви зависят лишь от локальных моделей. -/
theorem finite_certificate (fallback : Outcome K V)
    (valid : ∀ a, domain a → ∀ i, validUse (uses i) a) :
    ¬ JointlyRealizable (model uses domain) ↔
      ∃ a, domain a ∧ ∃ options : I → List (Pair K V),
        (∀ i, Menu (uses i) a (options i)) ∧ ∃ ids, Refuted options ids := by
  rw [joint_iff]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro a h
    obtain ⟨options,ok⟩ := Classical.axiomOfChoice fun i => menu_exists _ _ (valid a h i)
    exact Classical.byContradiction fun fail => no
      ⟨a,h,options,ok,(finite_refutation a uses fallback _ (valid a h) ok).mp fail⟩
  · rintro ⟨a,h,options,ok,bad⟩ all
    exact (finite_refutation a uses fallback options (valid a h) ok).mpr bad (all a h)

namespace Guarantee
open GuaranteePaths

def domainFor (d : File) (a : Assessment File Unit) := ∃ t, a = atDate d t

theorem exact (d : File) :
    JointlyRealizable (model (use d) (domainFor d)) ↔ check d = true := by
  rw [joint_iff]
  constructor
  · intro h
    exact (verified d ⟨0,0⟩).mpr (h _ ⟨_,rfl⟩)
  · rintro run _ ⟨t,rfl⟩
    exact (verified d t).mp run

/-- Размер долга берётся из варианта решения по ответственности.
Сумма платежа произвольна, включая переплату. -/
def recorded (d : File) (decision : Bool) : File :=
  {d with
    opening := award d decision
    liability := {d.liability with credited := min d.paid (award d decision)}}

theorem realized (d : File) (decision : Bool) :
    JointlyRealizable (model (use (recorded d decision)) (domainFor (recorded d decision))) := by
  apply (exact _).mpr
  apply (criterion _).mpr
  refine ⟨rfl,decision,?_⟩
  rfl

theorem bad_credit :
    ¬ JointlyRealizable (model (use (sample 60 75 75)) (domainFor (sample 60 75 75))) := by
  rw [exact,impossible.1]
  decide

end Guarantee
end Obligations.Audit.RegistryModel
