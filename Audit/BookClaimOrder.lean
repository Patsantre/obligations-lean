import Audit.BookClaimMutualTests
namespace Obligations.Audit.BookClaimOrder
open BookFill.Sales.Timed.OrderAudit.Timeline.Portfolio (Reorder arrangements arrangements_exact)
open BookClaimMutualOrder (self trans symm)
open BookClaimReplay (Doc)
open BookClaimHistory (Ledger)
open BookClaimMutualReview (Query Answer report)
open Surety (Moment)

inductive Verdict (β : Type) where
  | impossible
  | agreed (value : β)
  | disputed
  deriving DecidableEq

variable {α β : Type} [DecidableEq β]

def classify : List β → Verdict β
  | [] => .impossible
  | v :: vs => if vs.all (fun w => decide (w = v)) then .agreed v else .disputed

theorem empty (vs : List β) : classify vs = .impossible ↔ ∀ v, v ∉ vs := by
  cases vs with
  | nil => simp [classify]
  | cons v vs =>
    constructor
    · simp only [classify];split <;> simp
    · intro h; exact False.elim (h v (List.mem_cons_self ..))

theorem single (vs : List β) (v : β) :
    classify vs = .agreed v ↔ v ∈ vs ∧ ∀ w ∈ vs, w = v := by
  cases vs with
  | nil => simp [classify]
  | cons x xs =>
    simp only [classify]
    split <;> rename_i test <;> simp only [List.all_eq_true,decide_eq_true_eq] at test
    · constructor
      · rintro h; cases h
        refine ⟨List.mem_cons_self ..,?_⟩
        intro w mem; exact (List.mem_cons.mp mem).elim id (test w)
      · rintro ⟨_,h⟩; rw [h x (List.mem_cons_self ..)]
    · constructor
      · intro h;contradiction
      · rintro ⟨_,h⟩
        exact False.elim (test (fun w m => (h w (List.Mem.tail _ m)).trans
          (h x (List.mem_cons_self ..)).symm))

theorem conflict (vs : List β) : classify vs = .disputed ↔
    ∃ v ∈ vs, ∃ w ∈ vs, v ≠ w := by
  constructor
  · intro h
    cases vs with
    | nil => contradiction
    | cons x xs =>
      apply Classical.byContradiction
      intro no
      have same : classify (x :: xs) = .agreed x :=
        (single ..).mpr ⟨List.mem_cons_self .., fun w m => Classical.byContradiction
          (fun neq => no ⟨w,m,x,List.mem_cons_self ..,neq⟩)⟩
      rw [same] at h;contradiction
  · rintro ⟨v,h,w,k,ne⟩
    cases e : classify vs with
    | impossible => exact False.elim ((empty _).mp e v h)
    | agreed x =>
      have eq := ((single ..).mp e).2
      exact False.elim (ne ((eq v h).trans (eq w k).symm))
    | disputed => rfl

def values (allow : List α → Bool) (read : List α → β) (xs : List α) :=
  ((arrangements xs).filter allow).map read

theorem member (allow : List α → Bool) (read : List α → β) (xs : List α) (v : β) :
    v ∈ values allow read xs ↔ ∃ ys, Reorder xs ys ∧ allow ys = true ∧ read ys = v := by
  simp [values,List.mem_map,List.mem_filter,arrangements_exact,and_assoc]

theorem extensional (us vs : List β) (eq : ∀ v, v ∈ us ↔ v ∈ vs) :
    classify us = classify vs := by
  cases h : classify us with
  | impossible => exact Eq.symm ((empty _).mpr (fun v m => (empty _).mp h v ((eq v).mpr m)))
  | agreed v =>
    obtain ⟨m,u⟩ := (single ..).mp h
    exact Eq.symm ((single ..).mpr ⟨(eq v).mp m,fun w k => u w ((eq w).mpr k)⟩)
  | disputed =>
    obtain ⟨v,m,w,k,ne⟩ := (conflict ..).mp h
    exact Eq.symm ((conflict ..).mpr ⟨v,(eq v).mp m,w,(eq w).mp k,ne⟩)

abbrev Edge := String × String

/-- Первая запись представлена раньше второй. Оба номера однозначны. -/
def earlier (e : Edge) (xs : List Doc) : Bool :=
  e.1 != e.2 && (xs.map Forgiveness.Document.id).filter
    (fun x => x == e.1 || x == e.2) == [e.1,e.2]

def allowed (es : List Edge) (xs : List Doc) := es.all (fun e => earlier e xs)

def feasible (es : List Edge) (xs ys : List Doc) :=
  Reorder xs ys ∧ allowed es ys = true

variable (read : List Doc → Answer) (es : List Edge) (xs : List Doc)

def decideOrder := classify (values (allowed es) read xs)

theorem impossible_iff : decideOrder read es xs = .impossible ↔
    ¬ ∃ ys, feasible es xs ys := by
  rw [decideOrder,empty]
  constructor
  · rintro h ⟨ys,r,a⟩
    exact h _ ((member ..).mpr ⟨ys,r,a,rfl⟩)
  · intro h v m
    obtain ⟨ys,r,a,_⟩ := (member ..).mp m
    exact h ⟨ys,r,a⟩

theorem agreed_iff (v : Answer) : decideOrder read es xs = .agreed v ↔
    (∃ ys, feasible es xs ys) ∧ ∀ ys, feasible es xs ys → read ys = v := by
  rw [decideOrder,single]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨ys,r,a,_⟩ := (member ..).mp m
    exact ⟨⟨ys,r,a⟩,fun zs k => h _ ((member ..).mpr ⟨zs,k.1,k.2,rfl⟩)⟩
  · rintro ⟨⟨ys,f⟩,h⟩
    refine ⟨(member ..).mpr ⟨ys,f.1,f.2,h ys f⟩,?_⟩
    intro w m
    obtain ⟨zs,r,a,rfl⟩ := (member ..).mp m
    exact h zs ⟨r,a⟩

theorem disputed_iff : decideOrder read es xs = .disputed ↔
    ∃ ys zs, feasible es xs ys ∧ feasible es xs zs ∧ read ys ≠ read zs := by
  rw [decideOrder,conflict]
  constructor
  · rintro ⟨v,m,w,k,ne⟩
    obtain ⟨ys,r,a,rfl⟩ := (member ..).mp m
    obtain ⟨zs,q,b,rfl⟩ := (member ..).mp k
    exact ⟨ys,zs,⟨r,a⟩,⟨q,b⟩,ne⟩
  · rintro ⟨ys,zs,h,k,ne⟩
    exact ⟨_,(member ..).mpr ⟨ys,h.1,h.2,rfl⟩,_,(member ..).mpr ⟨zs,k.1,k.2,rfl⟩,ne⟩

theorem invariant (ys : List Doc) (order : Reorder xs ys) :
    decideOrder read es xs = decideOrder read es ys := by
  apply extensional
  intro v
  rw [member,member]
  exact ⟨fun ⟨zs,r,h⟩ => ⟨zs,trans (symm order) r,h⟩,fun ⟨zs,r,h⟩ => ⟨zs,trans order r,h⟩⟩

theorem refineOrder (more : List Edge) (v : Answer)
    (base : decideOrder read es xs = .agreed v) :
    decideOrder read (es ++ more) xs = .impossible ∨
    decideOrder read (es ++ more) xs = .agreed v := by
  rw [impossible_iff,agreed_iff]
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  refine ⟨Classical.byContradiction h,?_⟩
  intro ys f
  apply ((agreed_iff ..).mp base).2
  refine ⟨f.1,List.all_eq_true.mpr ?_⟩
  intro e m
  apply List.all_eq_true.mp f.2 e
  clear f h base
  induction es with
  | nil => cases m
  | cons a es ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact List.mem_cons_self ..
    · exact List.Mem.tail _ (ih mem)

theorem unrestricted (v : Answer) :
    decideOrder read [] xs = .agreed v ↔ BookClaimMutualOrder.review read xs = some v := by
  rw [agreed_iff,BookClaimMutualOrder.exactAnswer]
  exact ⟨fun h ys r => h.2 ys ⟨r,rfl⟩,fun h => ⟨⟨xs,self xs,rfl⟩,fun ys r => h ys r.1⟩⟩

end Obligations.Audit.BookClaimOrder
