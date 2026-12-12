import Audit.LossIntervals

namespace Obligations.Audit.LossRegistry
open Consistency Composition LocalVariants Paragraphs Repeated LossIntervals LossBalances
open IndependentGuarantee.BeneficiaryLiability SettlementPaths BalanceHistory
open Surety (Moment)
abbrev Facts := GuaranteeLossConsistency.History
abbrev Key := Payee × Moment × Field
abbrev App := LocalVariants.Use Facts Unit Key (fun _ => Option Nat)

variable {I : Type} (old : List SettlementSeries.Receipt) (xs : File Payee)
  (uses : I → App) (a : Assessment Facts Unit)

def Ready := ∀ i, validUse (uses i) a ∧
  ∀ _ : (uses i).applies a, ∀ x, Witness (RegistryModel.source uses i).model ((uses i).inputs a) x →
    ∀ k v, (uses i).encode x k = some v → a.cut.before k.2.1 = false

def Rigid := ∀ i, (uses i).applies a → ∀ x y,
    Witness (RegistryModel.source uses i).model ((uses i).inputs a) x →
    Witness (RegistryModel.source uses i).model ((uses i).inputs a) y →
    (uses i).encode x = (uses i).encode y

theorem rigid (ok : Ready uses a)
    (all : ∀ i, (uses i).applies a → fixed (uses i).number = true) : Rigid uses a := by
  intro i on x y w v
  obtain ⟨valid,eq⟩ := (ok i).1 on
  exact eq x y w v (fixed_same _ (all i on) _ _ _ _ valid w v)

def value (x : Shares) (k : Key) :=
  SharedBalances.rows xs portion x a k.1 k.2.1 k.2.2

def demands (i : I) (r : Payee) (n : Nat) :=
  (uses i).applies a → ∀ x, Witness (RegistryModel.source uses i).model ((uses i).inputs a) x →
    ∀ t f v, (uses i).encode x (r,t,f) = some v → result n (cash xs r t) f = v

theorem interval (i : I) (r : Payee) : NatInterval (demands xs uses a i r) := by
  intro l m u le ge low high on x w t f v hit
  have b := low on x w t f v hit
  have c := high on x w t f v hit
  cases v <;> cases f <;> simp only [result,Option.some.injEq] at * <;> first | contradiction | omega

theorem accept_iff (ok : Ready uses a) (one : Rigid uses a) (i : I) (x : Shares) :
    accepts (uses i) a (value xs a x) ↔ fits (demands xs uses a) i x := by
  constructor
  · intro acc
    have forced (r : Payee) (n : Nat) (eq : portion x r = some n) :
        demands xs uses a i r n := by
      intro on z w t f v hit
      obtain ⟨y,h,ext⟩ := acc on
      have past : a.cut.before t = false := (ok i).2 on z w _ _ hit
      rw [one i on z y w h] at hit
      have posted := ext _ _ hit
      simpa only [value,SharedBalances.rows,if_pos past,schedule,eq,SettlementSeries.ledger] using posted
    exact ⟨forced .bank _ rfl,forced .principal _ rfl,forced .surety _ rfl⟩
  · intro all on
    obtain ⟨z,w⟩ := (RegistryModel.source uses i).registered.realizable (entry (uses i).number).proved
      ((uses i).inputs a) ((ok i).1 on).1
    refine ⟨z,w,?_⟩
    rintro ⟨r,t,f⟩ v hit
    have past : a.cut.before t = false := (ok i).2 on z w _ _ hit
    simp only [value,SharedBalances.rows,if_pos past,schedule]
    cases r with
    | bank => exact all.1 on z w t f v hit
    | principal => exact all.2.1 on z w t f v hit
    | surety => exact all.2.2 on z w t f v hit

def combined := Composition.model (timeline old xs) (RegistryModel.model uses (Ready uses))
  Projection.identity Projection.identity
  (fun _ left right => ∀ k : Key, right.1 k = left.2 k.1 k.2.1 k.2.2)

def possible (i : I) (x : Shares) :=
  GuaranteeLossConsistency.model.possible a x ∧ accepts (uses i) a (value xs a x)

theorem criterion (ok : (combined old xs uses).admissible a) :
    (∃ o, Witness (combined old xs uses) a o) ↔
      ∃ x, GuaranteeLossConsistency.model.possible a x ∧
        ∀ i, accepts (uses i) a (value xs a x) := by
  constructor
  · rintro ⟨⟨⟨x,ys⟩,⟨o,locals⟩⟩,w⟩
    obtain ⟨l,r,agree⟩ := (Composition.witness_iff ..).mp w
    have eq : ys = SharedBalances.rows xs portion x a := l.1.2.1
    subst ys
    have same : o = value xs a x := funext agree
    subst o
    exact ⟨x,l.1.1,(RegistryModel.witness_iff uses (Ready uses) a _).mp ⟨locals,r⟩⟩
  · rintro ⟨x,h,all⟩
    obtain ⟨locals,r⟩ := (RegistryModel.witness_iff uses (Ready uses) a _).mpr all
    have l := SharedBalances.lift _ old xs portion a ok.1 x
      (GuaranteeLossConsistency.loss_witness a ok.1.1 x h)
    exact ⟨((x,SharedBalances.rows xs portion x a),(value xs a x,locals)),
      (Composition.witness_iff ..).mpr ⟨l,r,fun _ => rfl⟩⟩

theorem triples (ok : (combined old xs uses).admissible a) (one : Rigid uses a) :
    (∃ o, Witness (combined old xs uses) a o) ↔ Triples (possible xs uses a) := by
  rw [criterion old xs uses a ok]
  constructor
  · rintro ⟨x,h,all⟩ i j k
    exact ⟨x,⟨h,all i⟩,⟨h,all j⟩,h,all k⟩
  · intro test
    by_cases start : Nonempty I
    · obtain ⟨i⟩ := start
      have eq := accept_iff xs uses a ok.2 one
      unfold Triples possible at test
      simp only [eq] at test ⊢
      exact together a _ i (interval xs uses a) test
    · obtain ⟨x,w⟩ := GuaranteeLossConsistency.loss_realizable a ok.1.1
      exact ⟨x,w.1,fun i => False.elim (start ⟨i⟩)⟩

/-- Для неоднозначных записей выбирается один отчёт на применение,
одинаковый во всех проверяемых тройках. -/
abbrev Plan (I : Type) := I → ParagraphFields.Report Key (fun _ => Option Nat)

def Legal (plan : Plan I) :=
  ∀ i, (uses i).applies a → ∃ z,
    Witness (RegistryModel.source uses i).model ((uses i).inputs a) z ∧ (uses i).encode z = plan i

def freeze (plan : Plan I) (i : I) : App :=
  {uses i with encode := fun _ => plan i}

theorem freezeReady (ok : Ready uses a) (plan : Plan I) (legal : Legal uses a plan) :
    Ready (freeze uses plan) a := by
  intro i
  constructor
  · intro on
    exact ⟨((ok i).1 on).1,fun _ _ _ _ _ => rfl⟩
  · intro on _ _ k v hit
    obtain ⟨z,w,eq⟩ := legal i on
    exact (ok i).2 on z w k v (by rw [eq]; exact hit)

theorem allParagraphs (ok : (combined old xs uses).admissible a) :
    (∃ o, Witness (combined old xs uses) a o) ↔
      ∃ plan, Legal uses a plan ∧ Triples (possible xs (freeze uses plan) a) := by
  rw [criterion old xs uses a ok]
  constructor
  · rintro ⟨x,h,all⟩
    have choices (i : I) : ∃ line : ParagraphFields.Report Key (fun _ => Option Nat),
        (uses i).applies a → ∃ z,
          Witness (RegistryModel.source uses i).model ((uses i).inputs a) z ∧
          (uses i).encode z = line ∧ ParagraphFields.extendsReport (value xs a x) line := by
      by_cases on : (uses i).applies a
      · obtain ⟨z,w,e⟩ := all i on
        exact ⟨_,fun _ => ⟨z,w,rfl,e⟩⟩
      · exact ⟨fun _ => none,fun b => False.elim (on b)⟩
    obtain ⟨plan,spec⟩ := Classical.axiomOfChoice choices
    have each (i) : possible xs (freeze uses plan) a i x := by
      refine ⟨h,?_⟩
      intro on
      obtain ⟨z,w,_,e⟩ := spec i on
      exact ⟨z,w,e⟩
    refine ⟨plan,?_,fun i j k => ⟨x,each i,each j,each k⟩⟩
    intro i on
    obtain ⟨z,w,eq,_⟩ := spec i on
    exact ⟨z,w,eq⟩
  · rintro ⟨plan,legal,test⟩
    have ready : (combined old xs (freeze uses plan)).admissible a :=
      ⟨ok.1,freezeReady uses a ok.2 plan legal⟩
    have w := (triples old xs _ a ready (fun _ _ _ _ _ _ => rfl)).mpr test
    obtain ⟨x,h,all⟩ := (criterion old xs _ a ready).mp w
    refine ⟨x,h,?_⟩
    intro i on
    obtain ⟨z,v,eq⟩ := legal i on
    obtain ⟨_,_,e⟩ := all i on
    exact ⟨z,v,by rw [eq]; exact e⟩

open RegistrySearch VariantEnumeration ParagraphFields
variable [∀ i, Decidable ((uses i).applies a)] (ids : List I) (keys : List Key)
  (seed : ∀ i, Evidence (uses i) a)

/-- Список ключей покрывает каждую фактически публикуемую ячейку.
Перечислять все моменты времени не требуется. -/
def Supported := ∀ i, ∀ pair ∈ menu (uses i) a (seed i),
  ∀ b k v, pair b k = some v → k ∈ keys

def matchesApp (x : Shares) (i : I) :=
  (menu (uses i) a (seed i)).any fun p => [false,true].any fun b =>
    keys.all fun k => match p b k with
      | none => true
      | some v => decide (value xs a x k = v)

def solutions := (distributions a.history).filter fun x =>
  ids.all (matchesApp xs uses a keys seed x)

theorem matches_iff (ok : Ready uses a) (support : Supported uses a keys seed)
    (x : Shares) (i : I) :
    matchesApp xs uses a keys seed x i = true ↔ accepts (uses i) a (value xs a x) := by
  rw [(menu_exact _ _ (seed i) (ok i).1).1,matchesApp,List.any_eq_true]
  simp only [List.any_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨p,h,b,_,test⟩
    refine ⟨p,h,b,?_⟩
    intro k v hit
    simpa [hit] using test k (support i p h b k v hit)
  · rintro ⟨p,h,b,ext⟩
    refine ⟨p,h,b,by cases b <;> decide,?_⟩
    intro k _
    cases e : p b k with
    | none => rfl
    | some v => exact decide_eq_true (ext k v e)

theorem solutions_iff (ok : (combined old xs uses).admissible a)
    (cover : ∀ i, i ∈ ids) (support : Supported uses a keys seed) (x : Shares) :
    x ∈ solutions xs uses a ids keys seed ↔
      ∃ ys right, Witness (combined old xs uses) a ((x,ys),right) := by
  simp only [solutions,List.mem_filter,distributions_iff a ok.1.1,List.all_eq_true,
    matches_iff xs uses a keys seed ok.2 support]
  constructor
  · rintro ⟨h,all⟩
    obtain ⟨locals,r⟩ := (RegistryModel.witness_iff uses (Ready uses) a (value xs a x)).mpr
      (fun i => all i (cover i))
    have l := SharedBalances.lift _ old xs portion a ok.1 x h
    exact ⟨_,(value xs a x,locals),(Composition.witness_iff ..).mpr ⟨l,r,fun _ => rfl⟩⟩
  · rintro ⟨ys,⟨o,locals⟩,w⟩
    obtain ⟨l,r,agree⟩ := (Composition.witness_iff ..).mp w
    have eq : ys = SharedBalances.rows xs portion x a := l.1.2.1
    subst ys
    have same : o = value xs a x := funext agree
    subst o
    exact ⟨⟨l.1.1,l.2⟩,fun i _ =>
      (RegistryModel.witness_iff uses (Ready uses) a _).mp ⟨locals,r⟩ i⟩

end Obligations.Audit.LossRegistry
