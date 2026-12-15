import Audit.BookSpectrumRange
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookCoupled BookFill
variable {I : Type} (link : I → I → Prop) (ok : I → Nat → Prop) (m : Nat)

def complete (rs : List (I × List I)) :=
  rs.length ≤ 2^(m+1) ∧
  (∀ r ∈ rs, sample link m r.1 r.2 ∧
    ∀ n ≤ m, (∀ j ∈ r.2, ok j n) ↔ available link ok r.1 n) ∧
  ∀ i, ∃ r ∈ rs, equalAmounts link ok i r.1

theorem compress (cap : ∀ i n, ok i n → n ≤ m) :
    ∃ rs, complete link ok m rs := by
  obtain ⟨is,le,g⟩ := representatives link ok m cap
  let f := fun i => (i,(short link ok m i).choose)
  refine ⟨is.map f,by simpa using le,?_,?_⟩
  · intro r a
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    exact (short link ok m i).choose_spec
  intro i
  obtain ⟨j,a,b⟩ := g i
  exact ⟨f j,List.mem_map.mpr ⟨j,a,rfl⟩,b⟩

def amounts (test : I → Nat → Bool) (js : List I) :=
  (upto m).filter (fun n => js.all (fun j => test j n))

def check (test : I → Nat → Bool) (rs : List (I × List I)) :=
  rs.all (fun r => !(amounts m test r.2).isEmpty)

variable (test : I → Nat → Bool)

theorem recorded (exact : ∀ i n, test i n = true ↔ ok i n)
    (cap : ∀ i n, ok i n → n ≤ m)
    (rs : List (I × List I)) (h : complete link ok m rs) (r) (a : r ∈ rs) (n : Nat) :
    n ∈ amounts m test r.2 ↔ available link ok r.1 n := by
  simp only [amounts,List.mem_filter,range_exact,List.all_eq_true,exact]
  constructor
  · exact fun g => ((h.2.1 _ a).2 n g.1).mp g.2
  intro g
  have b := cap _ _ (g _ (.self _))
  exact ⟨b,((h.2.1 _ a).2 n b).mpr g⟩

theorem check_exact (exact : ∀ i n, test i n = true ↔ ok i n)
    (cap : ∀ i n, ok i n → n ≤ m)
    (rs : List (I × List I)) (h : complete link ok m rs) :
    check m test rs = true ↔ simultaneous link ok := by
  have live (ns : List Nat) : (!ns.isEmpty) = true ↔ ∃ n, n ∈ ns := by
    cases ns with
    | nil => simp [List.isEmpty]
    | cons n ns => exact iff_of_true rfl ⟨n,.head _⟩
  rw [components,check,List.all_eq_true]
  constructor
  · intro a i
    obtain ⟨r,b,g⟩ := h.2.2 i
    obtain ⟨n,t⟩ := (live _).mp (a _ b)
    exact ⟨n,(g n).mpr ((recorded _ _ _ _ exact cap _ h _ b n).mp t)⟩
  intro a r b
  obtain ⟨n,g⟩ := a r.1
  exact (live _).mpr ⟨n,(recorded _ _ _ _ exact cap _ h _ b n).mpr g⟩

end Obligations.Audit.BookSpectrum
