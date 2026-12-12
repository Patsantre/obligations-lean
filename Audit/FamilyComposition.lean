import Audit.FiniteOutcomes

namespace Obligations.Consistency.Family
open Composition

/-- Все части получают факты из одной истории. Их исходы считываются из
одного результата дела, в котором можно разделять общие суммы и объекты. -/
structure Part (H R O : Type) where
  History : Type
  Reading : Type
  Rule : Type
  Claim : Type
  Finding : Type
  Outcome : Type
  localModel : Model History Reading Rule Claim Finding Outcome
  inputs : Projection H R History Reading
  outcome : O → Outcome
  applies : Assessment H R → Prop

variable {I H R O : Type} (parts : I → Part H R O)
variable (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)

/-- Допустимость общей истории задаётся отдельно. Ошибка в предпосылках
применимой части остаётся обязательством доказательства при её включении. -/
def model : Model H R (Σ i, (parts i).Rule) (Σ i, (parts i).Claim) (O → Prop) O where
  admissible := domain
  possible a o := possible a o ∧ ∀ i, (parts i).applies a →
    (parts i).localModel.possible ((parts i).inputs a) ((parts i).outcome o)
  derives a rule claim pred := ∃ i n c f, rule = ⟨i,n⟩ ∧ claim = ⟨i,c⟩ ∧
    (parts i).applies a ∧ (parts i).localModel.derives ((parts i).inputs a) n c f ∧
    pred = fun o => (parts i).localModel.satisfies ((parts i).outcome o) c f
  satisfies o _ pred := pred o
  gap a claim := (parts claim.1).applies a ∧
    (parts claim.1).localModel.gap ((parts claim.1).inputs a) claim.2

theorem witness_iff (a : Assessment H R) (o : O) :
    Witness (model parts domain possible) a o ↔ possible a o ∧
      ∀ i, (parts i).applies a → Witness (parts i).localModel ((parts i).inputs a) ((parts i).outcome o) := by
  constructor
  · rintro ⟨⟨ok,localOk⟩,all⟩
    refine ⟨ok,fun i active => ⟨localOk i active,fun n c f d => ?_⟩⟩
    exact all ⟨i,n⟩ ⟨i,c⟩ _ ⟨i,n,c,f,rfl,rfl,active,d,rfl⟩
  · rintro ⟨ok,localOk⟩
    refine ⟨⟨ok,fun i active => (localOk i active).1⟩,?_⟩
    rintro _ _ _ ⟨i,n,c,f,rfl,rfl,active,d,rfl⟩
    exact (localOk i active).2 n c f d

/-- Каждая часть получает свой допустимый случай из общей истории. Для
сборки требуется один глобально возможный исход с нужными проекциями. -/
theorem joint_of_lift
    (valid : ∀ a, domain a → ∀ i, (parts i).applies a →
      (parts i).localModel.admissible ((parts i).inputs a))
    (localJoint : ∀ i, JointlyRealizable (parts i).localModel)
    (lift : ∀ a, domain a →
      ∀ xs : (i : I) → (parts i).applies a → (parts i).Outcome,
      (∀ i h, Witness (parts i).localModel ((parts i).inputs a) (xs i h)) →
      ∃ o, possible a o ∧ ∀ i h, (parts i).outcome o = xs i h) :
    JointlyRealizable (model parts domain possible) := by
  intro a ha
  have witnesses (i : I) (h : (parts i).applies a) :=
    localJoint i ((parts i).inputs a) (valid a ha i h)
  obtain ⟨o,ok,eq⟩ := lift a ha (fun i h => (witnesses i h).choose)
    (fun i h => (witnesses i h).choose_spec)
  exact ⟨o,(witness_iff ..).mpr ⟨ok,fun i h => eq i h ▸ (witnesses i h).choose_spec⟩⟩

/-- Если перечислены все глобально возможные результаты на срезе,
несовместимость обнаруживает набор применимых частей не длиннее списка. -/
theorem conflict_iff (a : Assessment H R) (os : List O)
    (complete : ∀ o, possible a o ↔ o ∈ os) :
    (¬ ∃ o, Witness (model parts domain possible) a o) ↔
      ∃ failed : List {i // (parts i).applies a}, failed.length ≤ os.length ∧
        ∀ o ∈ os, ∃ i ∈ failed,
          ¬ Witness (parts i.val).localModel ((parts i.val).inputs a) ((parts i.val).outcome o) := by
  let holds := fun o (i : {i // (parts i).applies a}) =>
    Witness (parts i.val).localModel ((parts i.val).inputs a) ((parts i.val).outcome o)
  apply Iff.trans _ (finite_outcome_conflict os holds)
  apply not_congr
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨ok,all⟩ := (witness_iff ..).mp w
    exact ⟨o,(complete o).mp ok,fun i => all i.val i.property⟩
  · rintro ⟨o,mem,all⟩
    exact ⟨o,(witness_iff ..).mpr ⟨(complete o).mpr mem,fun i h => all ⟨i,h⟩⟩⟩

def part (m : Model J S N C F X) (p : Projection H R J S) (out : O → X) : Part H R O :=
  ⟨J,S,N,C,F,X,m,p,out,fun _ => True⟩

section Pair
variable (l : Model HL RL NL CL FL X) (r : Model HR RR NR CR FR Y)
variable (lp : Projection H R HL RL) (rp : Projection H R HR RR)
variable (agree : Assessment H R → X → Y → Prop)

def pair : Bool → Part H R (X × Y)
  | false => part l lp Prod.fst
  | true => part r rp Prod.snd

def pairModel :=
  model (pair l r lp rp) (fun a => l.admissible (lp a) ∧ r.admissible (rp a))
    (fun a o => agree a o.1 o.2)

theorem pair_witness (a : Assessment H R) (o : X × Y) :
    Witness (pairModel l r lp rp agree) a o ↔ Witness (Composition.model l r lp rp agree) a o := by
  unfold pairModel
  rw [witness_iff,Composition.witness_iff]
  constructor
  · rintro ⟨ok,both⟩
    exact ⟨both false trivial,both true trivial,ok⟩
  · rintro ⟨one,two,ok⟩
    refine ⟨ok,?_⟩
    intro i _
    cases i <;> assumption

theorem pair_joint :
    JointlyRealizable (pairModel l r lp rp agree) ↔
    JointlyRealizable (Composition.model l r lp rp agree) := by
  constructor <;> intro joint a valid <;> obtain ⟨o,w⟩ := joint a valid
  · exact ⟨o,(pair_witness ..).mp w⟩
  · exact ⟨o,(pair_witness ..).mpr w⟩

end Pair
end Obligations.Consistency.Family
