import Annotated
namespace Ledger.Detail
open Audit Narrow
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem not_blank (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex)
    (h : verify k v vs doc = true) :
    doc ≠ [] ∧ (∀ a ∈ doc, a.proposed ≠ []) := by
  obtain ⟨⟨_,non,_⟩,s,c⟩ := (check_iff ..).mp h
  refine ⟨?_,?_⟩
  · rintro rfl
    cases vs with
    | nil => exact non rfl
    | cons v vs =>
      obtain ⟨h,x,_⟩ := c v (by simp)
      contradiction
  · intro a ha empty
    have m := (belongs ..).mpr (s a ha).2
    rw [empty,no_empty] at m
    contradiction

/-- Существование выводится из возможности каждой ветви. Таблица
подлинных ведомостей в доказательстве не используется. -/
def demonstrate (k : Guard) (x : Facts) : Block :=
  ⟨x,match k x with | .ready m .. => image m | .stop .. => []⟩
theorem domain (k : Guard) (v : Facts) (vs : List Facts) :
    Scope k v vs ↔ ∃ doc, doc ≠ [] ∧ verify k v vs doc = true := by
  constructor
  · intro scope
    let s := vs.map (demonstrate k)
    have good : verify k v vs s = true := by
      refine (check_iff ..).mpr ⟨scope,?_,?_⟩
      · intro a h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        refine ⟨hx,(belongs ..).mp ?_⟩
        have admiss := scope.2.2 x hx
        simp only [demonstrate]
        cases t : k x with
        | stop r u => rw [t] at admiss;contradiction
        | ready m q b => exact realized m
      · exact fun x hx => ⟨_,List.mem_map_of_mem _ hx,rfl⟩
    exact ⟨s,(not_blank _ _ _ _ good).1,good⟩
  · rintro ⟨s,_,h⟩
    exact ((check_iff ..).mp h).1

theorem same_block (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex)
    (h : verify k v vs doc = true) (a : Block) (mem : a ∈ doc) :
    resultOf k a = answerAt (k a.facts) := by
  have q := (check_iff ..).mp h
  have s := q.2.1 a mem
  have t := q.1.2.2 _ s.1
  simp only [resultOf,agrees_with_facts _ _ ((belongs ..).mpr s.2),answerAt,t,if_true]
  cases byFacts (k a.facts) <;> rfl

theorem read_all (k : Guard) (doc : Annex) (d : Data) :
    readBlocks k doc = some d ↔ doc ≠ [] ∧ ∀ a ∈ doc, resultOf k a = some d := by
  cases doc with
  | nil => simp [readBlocks]
  | cons x xs =>
    simp only [readBlocks,List.all_eq_true,decide_eq_true_eq]
    simp [List.mem_cons]
    split
    · rename_i h
      exact ⟨fun a => ⟨a,fun y hy => (h y hy).trans a⟩,fun a => a.1⟩
    · rename_i bad
      exact ⟨fun h => by contradiction,
        fun a => False.elim (bad (fun y hy => (a.2 y hy).trans a.1.symm))⟩

theorem issued_iff (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex) (d : Data) :
    issue k v vs doc = some d ↔ verify k v vs doc = true ∧ across k vs = some d := by
  simp only [issue]
  split
  · rename_i h
    obtain ⟨scope,valid,complete⟩ := (check_iff ..).mp h
    rw [read_all,across_iff]
    constructor
    · rintro ⟨_,ok⟩
      refine ⟨h,scope.2.1,?_⟩
      intro x hx
      obtain ⟨b,hb,e⟩ := complete x hx
      rw [← e,← same_block k v vs doc h b hb]
      exact ok b hb
    · rintro ⟨_,_,eq⟩
      exact ⟨(not_blank _ _ _ _ h).1,fun a ha =>
        (same_block k v vs doc h a ha).trans (eq _ (valid a ha).1)⟩
  · rename_i e
    simp [e]

/-- Если разрешены все продолжения, ни один вывод не подтверждается
только за счёт отсутствующей строки или отсутствующего продолжения. -/
theorem all_answers (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex) (d : Data) :
    issue k v vs doc = some d ↔
    verify k v vs doc = true ∧ vs ≠ [] ∧
    ∀ x ∈ vs, (∃ s, accepts (k x) s = true) ∧
      ∀ s, accepts (k x) s = true → answer (k x) s = some (.value d) := by
  simp only [issued_iff,across_iff,from_document]

def Allowed (g : Gate) (r : Row) :=
  ∃ m q b, g = .ready m q b ∧ Licensed m r
theorem supported (g : Gate) (r : Row) : fromCase g r = true ↔ Allowed g r := by
  cases g <;> simp [fromCase,branch,List.any_eq_true,Allowed,Licensed]

theorem all_rows (g : Gate) (s : Sheet) (hg : admissible g = true) :
    includes g s = true ↔ ∀ r, Allowed g r → r ∈ s := by
  cases g with
  | stop => contradiction
  | ready m q b => simp [includes,Allowed,Exchange.covers_iff]

theorem union_iff (k : Guard) (v : Facts) (vs : List Facts) (s : Sheet) :
    literal k v vs s = true ↔ Scope k v vs ∧
      ∀ r, r ∈ s ↔ ∃ x ∈ vs, Allowed (k x) r := by
  simp only [literal,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,supported,scope_iff]
  constructor
  · rintro ⟨⟨scope,ok⟩,all⟩
    refine ⟨scope, fun r => ⟨ok r,?_⟩⟩
    rintro ⟨x,mem,allowed⟩
    exact (all_rows _ _ (scope.2.2 x mem)).mp (all x mem) r allowed
  · rintro ⟨scope,both⟩
    refine ⟨⟨scope,fun r => (both r).mp⟩,?_⟩
    exact fun x hx => (all_rows _ _ (scope.2.2 x hx)).mpr
      (fun r hr => (both r).mpr ⟨x,hx,hr⟩)


/-- Стирание меток сохраняет множество строк, но может скрыть
отсутствие целого блока для второй версии с теми же последствиями. -/
def flatten (doc : Annex) := doc.bind Block.proposed
theorem mem_flatten (r : Row) (doc : Annex) :
    r ∈ flatten doc ↔ ∃ b ∈ doc, r ∈ b.proposed := by
  induction doc with
  | nil => simp [flatten]
  | cons a ds ih =>
    change (r ∈ a.proposed ++ flatten ds) ↔ _
    simp only [in_sum,ih,List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,w⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,w⟩
    · rintro ⟨b,rfl|hb,w⟩
      · exact Or.inl w
      · exact Or.inr ⟨_,hb,w⟩

theorem forget (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex)
    (h : verify k v vs doc = true) :
    literal k v vs (flatten doc) = true := by
  obtain ⟨scope,backed,cover⟩ := (check_iff ..).mp h
  refine (union_iff ..).mpr ⟨scope,?_⟩
  intro r
  rw [mem_flatten]
  constructor
  · rintro ⟨b,hb,w⟩
    obtain ⟨mem,m,q,a,e,all⟩ := backed b hb
    exact ⟨_,mem,m,q,a,e,(all r).mp w⟩
  · rintro ⟨x,hx,m,q,a,e,hr⟩
    obtain ⟨b,hb,rfl⟩ := cover x hx
    obtain ⟨_,m',q',a',e',all⟩ := backed b hb
    rw [e] at e'
    cases e'
    exact ⟨_,hb,(all r).mpr hr⟩

end Ledger.Detail
