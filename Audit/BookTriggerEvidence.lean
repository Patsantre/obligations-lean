import Audit.BookTriggerActions
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

structure Request where
  day : Nat
  last : Nat
  expected : Status
  deriving DecidableEq

def needs (r : Request) : Option AbsenceFinding :=
  if h : r.last ≤ r.day then
    if r.expected = .met r.last then some ⟨r.day,r.last,h⟩ else none
  else none

def canonical (rs : List Request) := rs.filterMap needs

def matchesAll (xs : List Trigger) (rs : List Request) (fs : List AbsenceFinding) :=
  ∀ r ∈ rs, result xs fs r.day r.last = r.expected

theorem met_iff (xs : List Trigger) (fs : List AbsenceFinding) (day last : Nat) :
    result xs fs day last = .met last ↔ ¬ byDate xs day last ∧ covers fs day last := by
  have mature (c : covers fs day last) : last ≤ day := by
    obtain ⟨f,_,a,b⟩ := c
    exact Nat.le_trans b (Nat.le_trans f.historical a)
  have e : fs.any (fun f => f.availableOn ≤ day && last ≤ f.coversThrough) = true ↔
      covers fs day last := by simp [covers,List.any_eq_true]
  rw [result_rule]
  rw [← earliest_iff,← e]
  rw [← e] at mature
  split
  · simp_all
  split
  · rename_i h
    have no := fun c => (Nat.not_le_of_lt h) (mature c)
    exact iff_of_false (by simp) (fun u => no u.2)
  split <;> simp_all

private theorem member (rs : List Request) (f : AbsenceFinding) :
    f ∈ canonical rs ↔ ∃ r ∈ rs, needs r = some f := by
  unfold canonical
  induction rs with
  | nil => simp [List.filterMap]
  | cons r rs ih =>
    cases h : needs r <;> simp [List.filterMap,h,List.mem_cons,ih,or_and_right,exists_or,eq_comm (a := f)]

theorem needed_iff (rs : List Request) (day last : Nat) :
    covers (canonical rs) day last ↔
      ∃ r ∈ rs, r.last ≤ r.day ∧ r.expected = .met r.last ∧ r.day ≤ day ∧ last ≤ r.last := by
  constructor
  · rintro ⟨f,h,u,v⟩
    obtain ⟨r,m,q⟩ := (member _ _).mp h
    unfold needs at q
    split at q <;> try contradiction
    split at q <;> try contradiction
    cases q
    exact ⟨r,m,by assumption,by assumption,u,v⟩
  rintro ⟨r,m,h,e,a,b⟩
  exact ⟨⟨r.day,r.last,h⟩,(member _ _).mpr ⟨r,m,by simp [needs,h,e]⟩,a,b⟩

theorem least {xs : List Trigger} {rs : List Request} {fs : List AbsenceFinding}
    (h : matchesAll xs rs fs) (day last : Nat) :
    covers (canonical rs) day last → covers fs day last := by
  rw [needed_iff]
  rintro ⟨r,m,_,e,a,b⟩
  obtain ⟨f,u,v,w⟩ := ((met_iff _ _ _ _).mp ((h r m).trans e)).2
  exact ⟨f,u,Nat.le_trans v a,Nat.le_trans b w⟩

theorem canonical_iff (xs : List Trigger) (rs : List Request) :
    (∃ fs, matchesAll xs rs fs) ↔ matchesAll xs rs (canonical rs) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨fs,h⟩ r m
  have e := h r m
  rw [result_rule] at e ⊢
  have eq (gs : List AbsenceFinding) :
      gs.any (fun f => f.availableOn ≤ r.day && r.last ≤ f.coversThrough) = true ↔
      covers gs r.day r.last := by simp [covers,List.any_eq_true]

  split <;> rename_i a <;> simp only [a,if_true,if_false] at e <;> try exact e
  split <;> rename_i b <;> simp only [b,if_true,if_false] at e <;> try exact e
  split
  · rename_i c
    rw [if_pos ((eq fs).mpr (least h _ _ ((eq _).mp c)))] at e
    exact e
  rename_i nc
  split at e
  · exact False.elim (nc ((eq _).mpr ((needed_iff _ _ _).mpr
      ⟨r,m,Nat.le_of_not_lt b,e.symm,Nat.le_refl _,Nat.le_refl _⟩)))
  exact e

end Obligations.Audit.BookTrigger
