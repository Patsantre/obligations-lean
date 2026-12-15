import Audit.RegistryConservative

namespace Obligations.Audit.RegistryViews
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {G I H R K : Type} {V : K → Type}

/-- Один индекс группы задаёт источник, факты, дату и трактовку.
Разные строки этого источника получают один и тот же полный ответ. -/
abbrev Rows (G I K : Type) (V : K → Type) :=
  G → Report (I × K) (fun p => V p.2)

def flatten (rs : Rows G I K V) (p : G × I) : Report K V :=
  fun k => rs p.1 (p.2,k)

def repeatFields (o : Outcome K V) : Outcome (I × K) (fun p => V p.2) :=
  fun p => o p.2

variable (u : G → Use H R (I × K) (fun p => V p.2))
  (domain : Assessment H R → Prop) (a : Assessment H R)

abbrev Result := Outcome K V × ((g : G) → Option (Input (u g)))

def expand (out : Result u) : RegistryModel.Result u := (repeatFields out.1,out.2)

def model : Model H R (RegistryModel.Rule u) (RegistryModel.Claim u)
    (RegistryModel.Result u → Prop) (Result u) where
  admissible := domain
  possible t out := (RegistryModel.model u domain).possible t (expand u out)
  derives := (RegistryModel.model u domain).derives
  satisfies out := (RegistryModel.model u domain).satisfies (expand u out)
  gap := (RegistryModel.model u domain).gap

theorem witness (out : Result u) :
    Witness (model u domain) a out ↔
      Witness (RegistryModel.model u domain) a (expand u out) := Iff.rfl

theorem gap (c : RegistryModel.Claim u) :
    (model u domain).gap a c ↔ (u c.1).applies a ∧
      (RegistryModel.source u c.1).model.gap ((u c.1).inputs a) c.2 := Iff.rfl

theorem exact (o : Outcome K V) :
    (∃ locals, Witness (model u domain) a (o,locals)) ↔
      ∀ g, (u g).applies a → ∃ x, Witness (RegistryModel.source u g).model ((u g).inputs a) x ∧
        ∀ i k v, (u g).encode x (i,k) = some v → o k = v := by
  change (∃ locals, Witness (RegistryModel.model u domain) a (repeatFields o,locals)) ↔ _
  rw [RegistryModel.witness_iff]
  apply forall_congr'
  intro g
  unfold accepts
  apply forall_congr'
  intro _
  apply exists_congr
  intro x
  constructor
  · exact fun h => ⟨h.1,fun i k => h.2 (i,k)⟩
  rintro ⟨w,h⟩
  exact ⟨w,fun p => h p.1 p.2⟩

theorem joint_iff : JointlyRealizable (model u domain) ↔
    ∀ t, domain t → ∃ o : Outcome K V, ∀ g, (u g).applies t →
      ∃ x, Witness (RegistryModel.source u g).model ((u g).inputs t) x ∧
        ∀ i k v, (u g).encode x (i,k) = some v → o k = v := by
  constructor
  · intro joint t h
    obtain ⟨⟨o,locals⟩,w⟩ := joint t h
    exact ⟨o,(exact u domain t o).mp ⟨locals,w⟩⟩
  intro ok t h
  obtain ⟨o,fit⟩ := ok t h
  obtain ⟨locals,w⟩ := (exact u domain t o).mpr fit
  exact ⟨(o,locals),w⟩

end Obligations.Audit.RegistryViews
