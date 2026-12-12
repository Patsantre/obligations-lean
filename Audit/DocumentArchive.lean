import Audit.SettlementDocuments

namespace Obligations.Audit.DocumentArchive
open SettlementBook SettlementSeries SettlementDocuments
open Surety (Moment)

structure Stamp (A : Type) where
  atTime : Moment
  purpose : A
  deriving DecidableEq

abbrev Line (A : Type) := Entry (Stamp A)

variable {A : Type} (old : List Receipt) (xs : List (Line A)) (cut : Moment)

def visible := xs.filter fun x => !(cut.before x.claim.atTime)

def receipts (ys : List (Line A)) := ys.map Entry.receipt

/-- Повтор с тем же номером сохраняет первое по времени внесения
предъявление, когда новые документы добавляются в начало архива. -/
def unique : List (Line A) → List (Line A)
  | [] => []
  | x :: rest =>
    if (receipts rest).any (fun r => r.id == x.receipt.id) then unique rest
    else x :: unique rest

def batch := unique (visible xs cut)

def Valid := Consistent (visible xs cut) ∧
  ∀ x ∈ visible xs cut, ∀ y ∈ old, y.id ≠ x.receipt.id

def check [DecidableEq A] := SettlementBook.check (visible xs cut) &&
  (visible xs cut).all fun x => old.all fun y => decide (y.id ≠ x.receipt.id)

theorem check_iff [DecidableEq A] : check old xs cut = true ↔ Valid old xs cut := by
  simp only [check,Valid,Bool.and_eq_true,SettlementBook.check_iff,List.all_eq_true,decide_eq_true_eq]

theorem member (ys : List (Line A)) (ok : Consistent ys) (x : Line A) :
    x ∈ unique ys ↔ x ∈ ys := by
  induction ys with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun q h r m => ok q (.tail _ h) r (.tail _ m))
    rw [unique]
    split
    · rename_i h
      obtain ⟨r,m,e⟩ := List.any_eq_true.mp h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      have eq := ok q (.tail _ hq) p (.head _) (by simpa using e)
      subst q
      rw [tail,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ hq) id⟩
    · simp [tail]

theorem separate (ys : List (Line A)) (ok : Consistent ys) :
    Separate (receipts (unique ys)) := by
  induction ys with
  | nil => trivial
  | cons p ps ih =>
    have clean : Consistent ps := fun q h r m => ok q (.tail _ h) r (.tail _ m)
    rw [unique]
    split
    · exact ih clean
    · rename_i h
      refine ⟨?_,ih clean⟩
      intro r m e
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      exact h (List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨q,(member ps clean q).mp hq,rfl⟩,
        by simpa using e⟩)

theorem combined (ok : Valid old xs cut) :
    total (receipts (batch xs cut) ++ old) =
      sumCash ((batch xs cut).map fun x => x.receipt.cash) + total old := by
  unfold batch
  rw [counted _ _ (separate _ ok.1) (by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ok.2 x ((member _ ok.1 x).mp hx) q hq)]
  simp [receipts,Function.comp_def]

theorem visible_iff (x : Line A) :
    x ∈ visible xs cut ↔ x ∈ xs ∧ cut.before x.claim.atTime = false := by
  simp [visible,List.mem_filter]

theorem prior (ok : Valid old xs cut) (t : Moment) (le : cut.before t = false) :
    Valid old xs t := by
  have sub (x) (hx : x ∈ visible xs t) : x ∈ visible xs cut := by
    obtain ⟨m,e⟩ := (visible_iff ..).mp hx
    apply (visible_iff ..).mpr
    refine ⟨m,?_⟩
    simp [Moment.before] at e le ⊢
    omega
  exact ⟨fun p hp q hq => ok.1 p (sub _ hp) q (sub _ hq),
    fun p hp => ok.2 p (sub _ hp)⟩

theorem seen (ok : Valid old xs cut) (x : Line A) :
    x ∈ batch xs cut ↔ x ∈ xs ∧ cut.before x.claim.atTime = false :=
  (member _ ok.1 _).trans (visible_iff ..)

theorem unique_filter (ys : List (Line A)) (ok : Consistent ys) (f : Line A → Bool) :
    (unique ys).filter f = unique (ys.filter f) := by
  induction ys with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun q h r m => ok q (.tail _ h) r (.tail _ m))
    have same (onP : f p = true) :
        ((receipts (ps.filter f)).any fun r => r.id == p.receipt.id) = true ↔
        ((receipts ps).any fun r => r.id == p.receipt.id) = true := by
      rw [List.any_eq_true,List.any_eq_true]
      constructor
      · rintro ⟨r,m,e⟩
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
        exact ⟨_,List.mem_map.mpr ⟨q,(List.mem_filter.mp hq).1,rfl⟩,e⟩
      · rintro ⟨r,m,e⟩
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
        have eq := ok q (.tail _ hq) p (.head _) (by simpa using e)
        subst q
        exact ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hq,onP⟩,rfl⟩,e⟩
    cases h : f p with
    | false => rw [unique]; split <;> simp [List.filter,h,tail]
    | true => rw [unique]; split <;> simp only [List.filter,h,if_true,tail,unique,same h, *,if_false]

theorem snapshot (ok : Valid old xs cut) (t : Moment) (le : cut.before t = false) :
    visible (batch xs cut) t = batch xs t := by
  have consistent := ok.1
  unfold visible at consistent
  unfold batch visible
  rw [unique_filter _ consistent]
  congr 1
  clear consistent
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have earlier : cut.before x.claim.atTime = true → t.before x.claim.atTime = true := by
      simp [Moment.before] at le ⊢
      omega
    have tail : Valid old rest cut := by
      have sub (p) (m : p ∈ visible rest cut) : p ∈ visible (x :: rest) cut :=
        (visible_iff ..).mpr ⟨.tail _ ((visible_iff ..).mp m).1,((visible_iff ..).mp m).2⟩
      exact ⟨fun p hp q hq => ok.1 p (sub _ hp) q (sub _ hq),fun p hp => ok.2 p (sub _ hp)⟩
    cases h : cut.before x.claim.atTime with
    | true => simp [List.filter,h,earlier h,ih tail]
    | false => simp [List.filter,h,ih tail]

end Obligations.Audit.DocumentArchive
