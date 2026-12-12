import Audit.ParagraphFields
import Audit.CourtAwardParagraphs

namespace Obligations.Audit.ParagraphSharedFields
open Consistency Paragraphs ParagraphFields

variable {K : Type} {V : K → Type} [∀ k, DecidableEq (V k)]

def agrees (base row : Report K V) (keys : List K) : Bool :=
  keys.all fun k => match base k,row k with
    | some x,some y => decide (x = y)
    | _,_ => true

private theorem agrees_exact (keys : List K) (allKeys : ∀ k, k ∈ keys) (base row : Report K V) :
    agrees base row keys = true ↔ ∀ k x y, base k = some x → row k = some y → x = y := by
  constructor
  · intro ok k x y hx hy
    have test := List.all_eq_true.mp ok k (allKeys k)
    simpa [hx,hy] using test
  · intro same
    apply List.all_eq_true.mpr
    intro k _
    cases x : base k <;> cases y : row k <;> simp [x,y]
    exact same k _ _ x y

/-- Две ведомости разных параграфов могут задавать одно и то же поле.
Для независимого выбора по параграфам это поле должно быть уже установлено
общими данными дела. Проверяются только варианты, совместимые с ними. -/
def separates (keys : List K) (base : Report K V) (rows : Paragraph → List (Report K V)) :=
  ∀ p q, p ≠ q → ∀ u ∈ rows p, agrees base u keys = true →
    ∀ v ∈ rows q, agrees base v keys = true →
    ∀ k x y, u k = some x → v k = some y → (base k).isSome

def supported (keys : List K) (rows : Paragraph → List (Report K V)) (base : Report K V) :=
  ParagraphReview.paragraphs.all fun p => (rows p).any fun row => agrees base row keys

theorem supported_exact (keys : List K) (allKeys : ∀ k, k ∈ keys) (rows : Paragraph → List (Report K V))
    (base : Report K V) (separated : separates keys base rows) (fallback : Outcome K V) :
    supported keys rows base = true ↔
      ∃ o, extendsReport o base ∧ ∀ p, ∃ row ∈ rows p, extendsReport o row := by
  constructor
  · intro ok
    have each (p : Paragraph) : ∃ row ∈ rows p, agrees base row keys = true :=
      List.any_eq_true.mp (List.all_eq_true.mp ok p (ParagraphReview.covers p))
    let selected := fun p => (each p).choose
    have member p : selected p ∈ rows p := (each p).choose_spec.1
    have compatibleBase p : agrees base (selected p) keys = true := (each p).choose_spec.2
    have agreement p := (agrees_exact keys allKeys base (selected p)).mp (compatibleBase p)
    have joint : compatible selected := by
      intro p q k x y hx hy
      by_cases equal : p = q
      · subst q; exact Option.some.inj (hx.symm.trans hy)
      · have has := separated p q equal _ (member p) (compatibleBase p) _ (member q) (compatibleBase q) k x y hx hy
        cases b : base k with
        | none => simp [b] at has
        | some z => exact (agreement p k z x b hx).symm.trans (agreement q k z y b hy)
    let o : Outcome K V := fun k => (base k).getD (assemble selected fallback k)
    refine ⟨o,fun k v eq => by simp [o,eq],fun p => ⟨_,member p,?_⟩⟩
    intro k v seen
    cases b : base k with
    | none => simpa [o,b] using (assemble_exact selected fallback).mp joint p k v seen
    | some z => simpa [o,b] using agreement p k z v b seen
  · rintro ⟨o,common,parts⟩
    apply List.all_eq_true.mpr
    intro p _
    obtain ⟨row,mem,localOk⟩ := parts p
    exact List.any_eq_true.mpr ⟨row,mem,(agrees_exact keys allKeys ..).mpr
      (fun k x y one two => (common k x one).symm.trans (localOk k y two))⟩

/-- Общие ограничения дела задаются исчерпывающим списком допустимых
частичных ведомостей. Для каждой достаточно проверять продолжимость по
каждому параграфу, если его остальные поля независимы от остальных частей. -/
theorem registry_exact (keys : List K) (allKeys : ∀ k, k ∈ keys) (rows : Paragraph → List (Report K V))
    (roots : List (Report K V)) (fallback : Outcome K V) (parts : Paragraph → Family.Part H R (Outcome K V))
    (domain : Assessment H R → Prop) (possible : Assessment H R → Outcome K V → Prop) (a : Assessment H R)
    (legal : ∀ o, possible a o ↔ ∃ base ∈ roots, extendsReport o base)
    (localCoverage : ∀ p o, (∃ row ∈ rows p, extendsReport o row) ↔
      ((parts p).applies a → Composition.Witness (parts p).localModel ((parts p).inputs a) ((parts p).outcome o)))
    (separated : ∀ base ∈ roots, separates keys base rows) :
    roots.any (supported keys rows) = true ↔ ∃ o, Composition.Witness (Family.model parts domain possible) a o := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨base,member,ok⟩
    obtain ⟨o,common,all⟩ := (supported_exact keys allKeys rows base (separated base member) fallback).mp ok
    exact ⟨o,(Family.witness_iff ..).mpr ⟨(legal o).mpr ⟨base,member,common⟩,fun p => (localCoverage p o).mp (all p)⟩⟩
  · rintro ⟨o,w⟩
    obtain ⟨global,all⟩ := (Family.witness_iff ..).mp w
    obtain ⟨base,member,common⟩ := (legal o).mp global
    exact ⟨base,member,(supported_exact keys allKeys rows base (separated base member) fallback).mpr
      ⟨o,common,fun p => (localCoverage p o).mpr (all p)⟩⟩

namespace Court
variable {Id P : Type}
open CourtAwardRange CourtOffsetConsistency CourtCappedAward CourtCappedHistory CourtAwardParagraphs

/-- Установленный судом размер входит в обе записи. Пара остатков
принадлежит расчёту по ведомости. -/
inductive Field where | award | balances deriving DecidableEq
def Value : Field → Type
  | .award => Nat
  | .balances => Nat × Nat

instance (k : Field) : DecidableEq (Value k) := by cases k <;> unfold Value <;> infer_instance
abbrev Row := Report Field Value

private def fields := [Field.award,Field.balances]

def proposal (n : Nat) : Row
  | .award => some n
  | .balances => none

def account (n : Nat) (pair : Nat × Nat) : Row
  | .award => some n
  | .balances => some pair

private def emptyRow : Row := fun _ => none

def alternatives (range : Awards) (ledger : List Row) : Paragraph → List Row
  | ⟨.security,⟨4,_⟩⟩ => (CourtAwardCandidates.amounts range).map proposal
  | ⟨.liability,⟨2,_⟩⟩ => ledger
  | _ => [emptyRow]

private theorem all_alternatives (range : Awards) (ledger : List Row) (test : List Row → Bool)
    (neutral : test [emptyRow] = true) :
    (∀ p, test (alternatives range ledger p) = true) ↔
      test ((CourtAwardCandidates.amounts range).map proposal) = true ∧ test ledger = true := by
  constructor
  · intro all; exact ⟨all ⟨.security,4⟩,all ⟨.liability,2⟩⟩
  · rintro ⟨left,right⟩ p
    unfold alternatives
    split <;> assumption

def monetaryRows [DecidableEq Id] [DecidableEq P] (h : Hearing Id P) (c : Cut Id P) (xs : List Nat) :=
  xs.filterMap fun n => do
    let pair ← (balancesAt (c.view h).assessment c.file n).toOption
    if pair.1+pair.2 = c.total then some (account n pair) else none

theorem monetary_mem [DecidableEq Id] [DecidableEq P] (h : Hearing Id P) (c : Cut Id P)
    (xs : List Nat) (row : Row) : row ∈ monetaryRows h c xs ↔
      ∃ n ∈ xs, ∃ pair, balancesAt (c.view h).assessment c.file n = .ok pair ∧
        pair.1+pair.2 = c.total ∧ row = account n pair := by
  induction xs with
  | nil => simp [monetaryRows,List.filterMap]
  | cons n xs ih =>
    cases computed : balancesAt (c.view h).assessment c.file n with
    | error err => simp [monetaryRows,List.filterMap,computed,Except.toOption,List.mem_cons,or_and_right,exists_or] at ih ⊢; exact ih
    | ok pair =>
      by_cases total : pair.1+pair.2 = c.total <;>
        simp [monetaryRows,List.filterMap,computed,Except.toOption,total,List.mem_cons,or_and_right,exists_or] at ih ⊢ <;> simp [ih]

def allowsAmount [DecidableEq Id] [DecidableEq P] (h : Hearing Id P) (c : Cut Id P) (n : Nat) :=
  let v := (c.view h).assessment
  let range := awards v.history.accrued.amount v.history.floor v.reading
  supported fields (alternatives range (monetaryRows h c (CourtAwardCandidates.amounts range))) (proposal n)

/-- Числовая ветвь до внесения решения. Для полного возмещения общая сумма
проверяется по модели гл. 5 § 3, а выбор — по модели гл. 3 § 5. -/
theorem allows_exact [DecidableEq Id] [DecidableEq P] (h : Hearing Id P) (c : Cut Id P)
    (ledger : Ledger (c.view h) c.file) (full : c.file.limit = .full) (terms : c.file.limitTerms = none)
    (valid : PenaltyConsistency.court.admissible (c.view h).assessment) (n : Nat) :
    allowsAmount h c n = true ↔ Composition.Witness PenaltyConsistency.court (c.view h).assessment (some n) ∧
      ∃ pair, supports (Basis.full ledger full terms) n pair ∧ pair.1+pair.2 = c.total := by
  let v := (c.view h).assessment
  let range := awards v.history.accrued.amount v.history.floor v.reading
  let xs := CourtAwardCandidates.amounts range
  unfold allowsAmount supported
  dsimp only
  rw [List.all_eq_true]
  simp only [ParagraphReview.covers,forall_const]
  rw [all_alternatives range (monetaryRows h c xs) (fun rows => rows.any (agrees (proposal n) · fields)) (by rfl)]
  simp only [List.any_eq_true,List.mem_map]
  have ok : n ∈ xs ↔ Composition.Witness PenaltyConsistency.court v (some n) :=
    (CourtAwardCandidates.amounts_exact ..).trans (awards_exact v valid _)
  have both (k : Nat) : agrees (proposal n) (proposal k) fields = true ↔ n = k := by
    simp [agrees,proposal,fields,Value]
  have money (k : Nat) (pair : Nat × Nat) : agrees (proposal n) (account k pair) fields = true ↔ n = k := by
    simp [agrees,proposal,account,fields,Value]
  constructor
  · rintro ⟨_,row,mem,accepted⟩
    obtain ⟨k,inside,pair,computed,total,rfl⟩ := (monetary_mem ..).mp mem
    cases (money k pair).mp accepted
    exact ⟨ok.mp inside,pair,(supports_exact ..).mpr computed,total⟩
  · rintro ⟨court,pair,w,total⟩
    have mem := ok.mpr court
    exact ⟨⟨_,⟨n,mem,rfl⟩,(both n).mpr rfl⟩,account n pair,
      (monetary_mem ..).mpr ⟨n,mem,pair,(supports_exact ..).mp w,total,rfl⟩,(money n pair).mpr rfl⟩

private theorem balances_source (range : Awards) (ledger : List Row) (p : Paragraph)
    (mem : row ∈ alternatives range ledger p) (written : row .balances = some value) :
    p = ⟨.liability,2⟩ := by
  unfold alternatives at mem
  split at mem
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    contradiction
  · rfl
  · have eq : row = emptyRow := by simpa using mem
    rw [eq] at written
    contradiction

theorem separated_award (range : Awards) (ledger : List Row) (n : Nat) :
    separates fields (proposal n) (alternatives range ledger) := by
  intro p q diff u hu _ v hv _ k x y hx hy
  cases k with
  | award => rfl
  | balances =>
    exact False.elim (diff ((balances_source range ledger p hu hx).trans (balances_source range ledger q hv hy).symm))

theorem common_outcome [DecidableEq Id] [DecidableEq P] (h : Hearing Id P) (c : Cut Id P) (n : Nat) :
    let a := (c.view h).assessment
    let range := awards a.history.accrued.amount a.history.floor a.reading
    let rows := alternatives range (monetaryRows h c (CourtAwardCandidates.amounts range))
    allowsAmount h c n = true ↔ ∃ o, extendsReport o (proposal n) ∧ ∀ p, ∃ row ∈ rows p, extendsReport o row := by
  let fallback : Outcome Field Value := fun | .award => (0 : Nat) | .balances => ((0,0) : Nat × Nat)
  exact supported_exact fields (fun k => by cases k <;> simp [fields]) _ _ (separated_award _ _ n) fallback

section Examples
open CourtAwardHistory.Examples

private def pending : Cut String String :=
  ⟨beforeDecision.cut,beforeDecision.knownThrough,beforeDecision.ledger.file,20⟩

#guard ([11,12,16,20,21,39].filter (allowsAmount hearing pending)) == [12,16,20]

/-- Если общее поле не установлено, каждый параграф в отдельности
может согласиться с пустой ведомостью при несовместимых значениях. -/
example : supported fields (alternatives (.interval 12 12) [account 16 (16,4)]) emptyRow = true ∧
    ¬ ∃ o, ∀ p, ∃ row ∈ alternatives (.interval 12 12) [account 16 (16,4)] p, extendsReport o row := by
  constructor
  · rfl
  · rintro ⟨o,all⟩
    obtain ⟨left,hl,el⟩ := all ⟨.security,4⟩
    obtain ⟨right,hr,er⟩ := all ⟨.liability,2⟩
    change left ∈ [proposal 12] at hl
    change right ∈ [account 16 (16,4)] at hr
    have le : left = proposal 12 := by simpa using hl
    have re : right = account 16 (16,4) := by simpa using hr
    subst left; subst right
    have bad : (12 : Nat) = 16 := (el .award _ rfl).symm.trans (er .award _ rfl)
    contradiction

end Examples
end Court
end Obligations.Audit.ParagraphSharedFields
