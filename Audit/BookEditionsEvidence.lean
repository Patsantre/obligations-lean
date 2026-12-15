import Audit.BookEditionsTests
namespace Obligations.Audit.BookEditionsEvidence
open BookEditionsCase
open BookEditions
open BookAfterCut BookAfterCutOrder
open BookJointChoice (bind_mem)
open BookSameData (Facts Choice Expenses)
open BookAuthorArchive (Journal)
open Surety (Filing)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000


def visibleEq (d : Nat) (x y : Document) :=
  x.initial = y.initial ∧ ∀ a : Nat × Nat, a.1 ≤ d → (a ∈ x.amendments ↔ a ∈ y.amendments)

theorem sameRows (d : Nat) (x y : Document) (h : visibleEq d x y) (a : Nat × Nat) :
    a ∈ versions d x ↔ a ∈ versions d y := by
  simp only [versions,List.mem_cons,h.1,List.mem_map,List.mem_filter,decide_eq_true_iff]
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  exact and_congr ⟨fun u => ⟨(h.2 b u.2).mp u.1,u.2⟩,
    fun u => ⟨(h.2 b u.2).mpr u.1,u.2⟩⟩ Iff.rfl

theorem sameMenu (d : Nat) (x y : Document) (h : visibleEq d x y) (n : Nat) :
    n ∈ menu d x ↔ n ∈ menu d y := by
  rw [latest,latest]
  simp only [sameRows d x y h]

inductive Equivalent (d : Nat) : List Document → List Document → Prop where
  | empty : Equivalent d [] []
  | cons {x y xs ys} : visibleEq d x y → Equivalent d xs ys → Equivalent d (x::xs) (y::ys)

theorem sameAlternatives (d : Nat) (xs ys : List Document) (eq : Equivalent d xs ys) (vs : List Revision) :
    vs ∈ alternatives d xs ↔ vs ∈ alternatives d ys := by
  induction eq generalizing vs with
  | empty => exact Iff.rfl
  | @cons x y xs ys h _ ih =>
    simp only [alternatives,bind_mem,List.mem_map,sameMenu d x y h,ih,useAmount,h.1]

variable {z : Facts} {ps : History}
def matchQueries (q p : Request z ps) :=
  ∀ t docs n, q t docs n → ∃ ys, p t ys n ∧ Equivalent t.day docs ys

theorem includeAll (q p : Request z ps) (h : matchQueries q p)
    (t : Day z ps) (journal : Journal) (n : Nat) :
    inputs alternatives q t journal n → inputs alternatives p t journal n := by
  rintro ⟨xs,hx,vs,m,eq⟩
  obtain ⟨ys,hy,same⟩ := h t xs n hx
  exact ⟨ys,hy,vs,(sameAlternatives _ _ _ same _).mp m,eq⟩

theorem unchanged (q p : Request z ps) (h : matchQueries q p) (k : matchQueries p q) :
    inputs alternatives q = inputs alternatives p := by
  funext t js n
  exact propext ⟨includeAll q p h t js n,includeAll p q k t js n⟩

theorem invariant105 (q p : Request z ps) (h : matchQueries q p) (k : matchQueries p q)
    (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point) (r : Policy) :
    robust e xs zs r q ↔ robust e xs zs r p := by
  unfold robust
  rw [unchanged q p h k]


def conditional (f : Choice) : Wants z ps := fun t ys n => f (key t ys) = n

variable (e : Expenses) (xs : List BookShareHistory.Row) (zs : List BookBeneficiary.Point) (r : Policy)

theorem complete (q : Request z ps) :
    robust e xs zs r q ↔
    ∃ f, realizes (inputs alternatives q) f ∧
      (∀ t : Day z ps, ∀ ys, BookEffective.legal (key t ys) (f (key t ys))) ∧
      BookAfterCutCase.solved z ps e xs zs r (conditional f) := by
  constructor
  · rintro ⟨fr,b,s,f,u,v,a,h,k,w⟩
    exact ⟨f,k,fun t ys => a _ (reachable t ys),fr,b,s,f,u,v,a,h,fun _ _ _ hit => hit,w⟩
  rintro ⟨f,k,_,fr,b,s,g,u,v,a,h,fix,w⟩
  refine ⟨fr,b,s,g,u,v,a,h,?_,w⟩
  intro t ys n hit
  exact fix t ys n (k t ys n hit)

theorem flexible (start : BookSameData.View z) (ok : background e xs zs ps) :
    ∃ f, (∀ t : Day z ps, ∀ ys, BookEffective.legal (key t ys) (f (key t ys))) ∧
      BookAfterCutCase.solved z ps e xs zs r (conditional f) := by
  let free : Request z ps := fun _ _ _ => False
  have empty : robust e xs zs r free := by
    apply (joint105 _ _ _ _ start free).mpr
    refine ⟨ok,?_,?_⟩
    · rintro _ _ ⟨_,_,⟨_,bad,_⟩,_⟩
      exact False.elim bad
    rintro _ _ _ _ ⟨_,_,⟨_,bad,_⟩,_⟩
    exact False.elim bad
  obtain ⟨f,_,w⟩ := (complete _ _ _ _ free).mp empty
  exact ⟨f,w⟩

open BookEditionsTests (points caseAt base impossible)
open BookSameData (bill firstDay minorFile)

theorem distinction :
    (∀ n, ¬ robust bill [] points r (caseAt 100 700 n)) ∧
    ∃ f, BookAfterCutCase.solved minorFile payments9 bill [] points r (conditional f) ∧
      f (key early (BookSameData.claim 3 100 true)) ≤ 100 ∧
      400 ≤ f (key early (BookSameData.claim 3 700 true)) := by
  obtain ⟨f,h,w⟩ := flexible bill [] points r firstDay base
  exact ⟨impossible r,f,w,(h early (BookSameData.claim 3 100 true)).2,
    (h early (BookSameData.claim 3 700 true)).1⟩

end Obligations.Audit.BookEditionsEvidence
