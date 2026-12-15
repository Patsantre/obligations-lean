import Audit.BookSlotWork
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

variable {P : Type} [DecidableEq P] {a : ChoiceOfPerformance.Alternative P}

def answers (xs : List (Entry a)) : List (Nat × P) :=
  (winners xs).map fun x => (x.pick.day,x.pick.selected)

def certifies (xs : List (Entry a)) (day : Nat) (p : P) :=
  !(answers xs).isEmpty && (answers xs).all (· == (day,p))

theorem certifies_iff (xs : List (Entry a)) (cut day : Nat) (p : P) :
    certifies xs day p = true ↔ robust xs cut (some p) ∧
      ∀ x ∈ winners xs, x.pick.day = day := by
  rw [shared_answer]
  simp only [certifies,answers,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    List.mem_map,Prod.mk.injEq,Option.some.injEq]
  have ne : (!((winners xs).map fun x => (x.pick.day,x.pick.selected)).isEmpty) = true ↔
      winners xs ≠ [] := by cases winners xs <;> simp [List.isEmpty]
  rw [ne]
  constructor
  · rintro ⟨m,h⟩
    have facts (x) (w : x ∈ winners xs) :=
      Prod.mk.inj (h _ ⟨x,w,rfl⟩)
    exact ⟨⟨m,fun x w => (facts x w).2.symm⟩,fun x w => (facts x w).1⟩
  rintro ⟨⟨m,h⟩,d⟩
  refine ⟨m,?_⟩
  rintro _ ⟨x,w,rfl⟩
  exact Prod.mk.injEq .. |>.mpr ⟨d x w,(h x w).symm⟩

variable (contract : ChoiceOfPerformance.Alternative P) [DecidablePred contract.available]
  (limit : Term → Deadline contract.holder) (start : Trigger) (time : Allowance)
  (cal : Calendar) (formed cut known : Nat) (rs : List (Row P))

def reviewed (r : BookReview.Reading) :=
  validRows contract (limit (.afterEvent (BookReview.facts start known r) time)) cal formed cut rs

local notation "R" => reviewed contract limit start time cal formed cut known rs

theorem before_record (unknown : ∀ q, start.ruling = some q → known < q.availableOn) :
    R .declaration = R .retrospective := by
  have h : BookReview.facts start known .retrospective = start := by
    cases e : start.ruling with
    | none => simp [BookReview.facts,e]
    | some q => simp [BookReview.facts,e,Nat.not_le_of_lt (unknown q e)]
  unfold reviewed
  rw [h]; rfl

theorem no_common (d e : Nat) (p q : P)
    (u : certifies (R .declaration) d p = true)
    (v : certifies (R .retrospective) e q = true) (different : p ≠ q) :
    ¬ ∃ out, ∀ r, robust (R r) cut out := by
  rintro ⟨out,h⟩
  have unique (xs : List (Entry contract)) (x : P) (c : robust xs cut (some x))
      (s : robust xs cut out) : out = some x := by
    obtain ⟨ne,w⟩ := (shared_answer ..).mp s
    obtain ⟨k,m,_⟩ := minimum _ ne (fun z => z.span.lo)
    exact (w k m).trans (((shared_answer ..).mp c).2 k m).symm
  have i := unique _ p ((certifies_iff _ cut ..).mp u).1 (h .declaration)
  have j := unique _ q ((certifies_iff _ cut ..).mp v).1 (h .retrospective)
  exact different (Option.some.inj (i.symm.trans j))

end Obligations.Audit.BookSlot
