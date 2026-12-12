import Audit.ReturnCapacity
import Audit.ParagraphReview

/- Поиск общего денежного результата. Каждая строка задаёт интервалы для
всех требований сразу. Разные строки одной оценки нельзя смешивать.
Набор требований конечен, суммы не перебираются по денежным единицам. -/
namespace Obligations.Audit.AllocationSearch
open ReturnCapacity (sum distinct sum_le fill fill_ok)
open Consistency
variable {I J : Type}

structure Bounds (I : Type) where
  low : I → Nat
  high : I → Nat

def meet (a b : Bounds I) : Bounds I :=
  ⟨fun i => max (a.low i) (b.low i),fun i => min (a.high i) (b.high i)⟩

variable (ids : List I) (total : Nat)
def Fits (b : Bounds I) (x : I → Nat) :=
  ∀ i ∈ ids, b.low i ≤ x i ∧ x i ≤ b.high i

theorem meet_iff (a b : Bounds I) (x : I → Nat) :
    Fits ids (meet a b) x ↔ Fits ids a x ∧ Fits ids b x := by
  constructor
  · intro h
    constructor <;> intro i m <;> have q := h i m <;> simp only [meet] at q <;> omega
  · rintro ⟨l,r⟩ i m
    have u := l i m
    have v := r i m
    simp only [meet]
    omega

def room (b : Bounds I) : Bool :=
  ids.all (fun i => decide (b.low i ≤ b.high i)) &&
    decide (sum b.low ids ≤ total ∧ total ≤ sum b.high ids)

theorem necessary (b : Bounds I) (x : I → Nat) (ok : Fits ids b x)
    (balance : sum x ids = total) : room ids total b = true := by
  simp only [room,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  subst total
  exact ⟨fun i m => Nat.le_trans (ok i m).1 (ok i m).2,
    sum_le _ _ _ (fun i m => (ok i m).1),sum_le _ _ _ (fun i m => (ok i m).2)⟩

variable [DecidableEq I]
def choose (b : Bounds I) (i : I) :=
  b.low i + fill (fun j => b.high j - b.low j) ids (total - sum b.low ids) i

theorem sufficient (d : distinct ids) (b : Bounds I) (h : room ids total b = true) :
    Fits ids b (choose ids total b) ∧ sum (choose ids total b) ids = total := by
  simp only [room,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have bal := ReturnCapacity.sub ids b.high b.low h.1
  obtain ⟨exactSum,le,_⟩ := fill_ok (fun i => b.high i - b.low i) ids
    (total - sum b.low ids) d (by omega)
  constructor
  · intro i m
    have a := le i
    have l := h.1 i m
    unfold choose
    omega
  · unfold choose
    rw [ReturnCapacity.add ids b.low,exactSum]
    omega

variable (rows : J → List (Bounds I))

def Admits (js : List J) (x : I → Nat) :=
  ∀ j ∈ js, ∃ b ∈ rows j, Fits ids b x

def search : List J → Bounds I → List (I → Nat)
  | [],b => if room ids total b then [choose ids total b] else []
  | j :: js,b => (rows j).bind fun r =>
      let next := meet b r
      if room ids total next then search js next else []

theorem sound (d : distinct ids) (js : List J) (b : Bounds I) (x : I → Nat)
    (m : x ∈ search ids total rows js b) :
    Fits ids b x ∧ sum x ids = total ∧ Admits ids rows js x := by
  induction js generalizing b with
  | nil =>
    rw [search] at m
    split at m
    · rename_i h
      simp at m
      subst x
      obtain ⟨l,r⟩ := sufficient ids total d b h
      exact ⟨l,r,by simp [Admits]⟩
    · contradiction
  | cons j js ih =>
    rw [search] at m
    obtain ⟨r,mem,m⟩ := (Composition.member_bind ..).mp m
    dsimp only at m
    split at m
    · obtain ⟨fit,eq,rest⟩ := ih _ m
      obtain ⟨base,one⟩ := (meet_iff ..).mp fit
      refine ⟨base,eq,?_⟩
      intro k mk
      rcases List.mem_cons.mp mk with rfl | tail
      · exact ⟨r,mem,one⟩
      · exact rest k tail
    · contradiction

theorem complete (js : List J) (b : Bounds I) (x : I → Nat)
    (fit : Fits ids b x) (eq : sum x ids = total) (ok : Admits ids rows js x) :
    ∃ y, y ∈ search ids total rows js b := by
  induction js generalizing b with
  | nil =>
    rw [search,if_pos (necessary ids total b x fit eq)]
    exact ⟨_,.head _⟩
  | cons j js ih =>
    obtain ⟨r,mem,one⟩ := ok j (.head _)
    have next := (meet_iff ids b r x).mpr ⟨fit,one⟩
    obtain ⟨y,m⟩ := ih _ next (fun k mk => ok k (.tail _ mk))
    rw [search]
    refine ⟨y,(Composition.member_bind ..).mpr ⟨r,mem,?_⟩⟩
    dsimp only
    rwa [if_pos (necessary ids total _ _ next eq)]

end Obligations.Audit.AllocationSearch
