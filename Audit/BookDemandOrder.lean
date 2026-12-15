import Audit.BookDemandHistory
namespace Obligations.Audit.BookDemand
open PluralObligation
open BookRemedies (Reorder)
open Account (ExternalEvent)
variable {n face : Nat}

def peak : List (ExternalEvent n) → Nat
  | [] => 0
  | .demand _ k :: es => max k (peak es)
  | _ :: es => peak es

theorem bounds (es : List (ExternalEvent n)) :
    peak es ≤ need es ∧ need es ≤ cash es + peak es := by
  induction es with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons e es ih => cases e <;> simp only [peak,cash,need] <;> omega

theorem rearrange {es fs : List (ExternalEvent n)} (h : Reorder es fs) :
    cash es = cash fs ∧ peak es = peak fs ∧ (positive es ↔ positive fs) := by
  induction h with
  | keep => exact ⟨rfl,rfl,Iff.rfl⟩
  | front e _ ih => cases e <;> simp [cash,peak,positive,ih.1,ih.2.1,ih.2.2]
  | swap e f es =>
    cases e <;> cases f <;> simp [cash,peak,positive,Nat.add_comm,and_left_comm] <;> omega
  | chain _ _ h g => exact ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

theorem join_need (es fs : List (ExternalEvent n)) :
    need (es ++ fs) = max (need es) (cash es + need fs) := by
  induction es with
  | nil => simp [need,cash]
  | cons e es ih =>
    change need (e :: (es ++ fs)) = _
    cases e <;> simp only [need,cash,ih] <;> omega

theorem move_back {X : Type} (e : X) (x y : List X) :
    Reorder (e :: (x ++ y)) (x ++ (e :: y)) := by
  induction x with
  | nil => exact .keep _
  | cons i x ih => exact .chain (.swap _ _ _) (.front i ih)

theorem rotate {X : Type} (x y : List X) : Reorder (x ++ y) (y ++ x) := by
  induction x with
  | nil => simp; exact .keep _
  | cons i x ih => exact .chain (.front i ih) (move_back _ y x)

theorem extremes (es : List (ExternalEvent n)) :
    ∃ x y, Reorder es (x ++ y) ∧ cash x = 0 ∧ peak y = 0 := by
  induction es with
  | nil => exact ⟨[],[],.keep _,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨x,y,h,u,v⟩ := ih
    cases e with
    | demand i k => exact ⟨.demand i k :: x,y,.front _ h,u,v⟩
    | judgment i k => exact ⟨.judgment i k :: x,y,.front _ h,u,v⟩
    | satisfied i k =>
      refine ⟨x,.satisfied i k :: y,?_,u,v⟩
      exact .chain (.front _ h) (move_back _ x y)

theorem join_stats (x y : List (ExternalEvent n)) :
    cash (x ++ y) = cash x + cash y ∧ peak (x ++ y) = max (peak x) (peak y) := by
  induction x with
  | nil => simp [cash,peak]
  | cons e es ih =>
    change cash (e :: (es ++ y)) = _ ∧ peak (e :: (es ++ y)) = _
    cases e <;> simp only [cash,peak,ih.1,ih.2,true_and,and_true] <;> omega

theorem best_worst (es : List (ExternalEvent n)) :
    ∃ lo hi, Reorder es lo ∧ Reorder es hi ∧ need lo = max (cash es) (peak es) ∧
      need hi = cash es + peak es := by
  obtain ⟨x,y,h,u,v⟩ := extremes es
  refine ⟨x ++ y,y ++ x,h,.chain h (rotate x y),?_⟩
  obtain ⟨a,b,_⟩ := rearrange h
  obtain ⟨c,d⟩ := join_stats x y
  have t := cash_bound y
  have r := bounds x
  have s := bounds y
  rw [join_need,join_need]
  omega

theorem some_order (a : Ledger n face) (es : List (ExternalEvent n)) :
    (∃ fs, Reorder es fs ∧ valid a fs) ↔
      positive es ∧ cash es ≤ a.remaining ∧ peak es ≤ a.remaining := by
  constructor
  · rintro ⟨fs,h,g⟩
    obtain ⟨x,y,z⟩ := rearrange h
    obtain ⟨p,q⟩ := (exact_threshold _ _).mp g
    exact ⟨z.mpr p,by rw [x]; exact Nat.le_trans (cash_bound fs) q,by rw [y]; exact Nat.le_trans (bounds fs).1 q⟩
  obtain ⟨lo,_,h,_,e,_⟩ := best_worst es
  rintro ⟨p,r,s⟩
  exact ⟨lo,h,(exact_threshold _ _).mpr ⟨(rearrange h).2.2.mp p,by omega⟩⟩

theorem every_order (a : Ledger n face) (es : List (ExternalEvent n)) :
    (∀ fs, Reorder es fs → valid a fs) ↔ positive es ∧ cash es + peak es ≤ a.remaining := by
  constructor
  · obtain ⟨_,hi,_,h,_,e⟩ := best_worst es
    intro g
    obtain ⟨p,q⟩ := (exact_threshold _ _).mp (g hi h)
    exact ⟨(rearrange h).2.2.mpr p,by omega⟩
  rintro ⟨p,q⟩ fs h
  obtain ⟨x,y,z⟩ := rearrange h
  rw [x,y] at q
  exact (exact_threshold _ _).mpr ⟨z.mp p,Nat.le_trans (bounds fs).2 q⟩

end Obligations.Audit.BookDemand
