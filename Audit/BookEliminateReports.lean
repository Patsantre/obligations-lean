import Audit.BookEliminateSolver
namespace Obligations.Audit.BookEliminate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookBasis
variable {K : Type} {V : K → Type}
local notation "Row" => List (Report K V)

def joint (rs : List (Row)) := ∃ o : Outcome K V, ∀ r ∈ rs, ∃ x ∈ r, extendsReport o x

variable [∀ k, DecidableEq (V k)]

def compatible (ks : List K) (x y : Report K V) := ks.all (agreesAt x y)

theorem compat_exact (ks : List K) (x y : Report K V) :
    compatible ks x y = true ↔ ∀ k ∈ ks, ¬clash x y k := by
  simp only [compatible,List.all_eq_true,compareAt]

theorem laws (ks : List K) : Rules (compatible (V := V) ks) := by
  constructor
  · intro x
    apply (compat_exact ..).mpr
    rintro k _ ⟨v,w,h,g,ne⟩
    exact ne (Option.some.inj (h.symm.trans g))
  intro x y a
  apply (compat_exact ..).mpr
  rintro k m ⟨v,w,h,g,ne⟩
  exact (compat_exact ..).mp a _ m ⟨w,v,g,h,Ne.symm ne⟩

def inspect (ks : List K) (rs : List (Row)) := decideRows (compatible ks) rs

theorem necessary (ks : List K) (rs : List (Row)) (h : joint rs) : inspect ks rs = true := by
  obtain ⟨o,a⟩ := h
  apply (correct _ (laws ks) _).mpr
  refine ⟨fun x => extendsReport o x ∧ ∃ r ∈ rs, x ∈ r,?_,fun _ g => g.2,?_⟩
  · intro r m
    obtain ⟨x,b,e⟩ := a r m
    exact ⟨x,b,e,r,m,b⟩
  intro x f y g
  apply (compat_exact ..).mpr
  rintro k _ ⟨v,w,b,c,ne⟩
  exact ne ((f.1 k v b).symm.trans (g.1 k w c))

theorem sufficient (ks : List K) (rs : List (Row)) (full : Nonempty (Outcome K V))
    (enough : detects (rs.bind id) ks) (pass : inspect ks rs = true) : joint rs := by
  obtain ⟨o⟩ := full
  obtain ⟨P,c,m,h⟩ := (correct _ (laws ks) _).mp pass
  have mem (x) (g : P x) : x ∈ rs.bind id := BookJointChoice.bind_mem.mpr (m _ g)
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  let xs := (rs.bind id).filter (fun x => decide (P x))
  have sub (x) (g : x ∈ xs) : P x := of_decide_eq_true (List.mem_filter.mp g).2
  have coh : coherent xs := by
    intro x a y b k bad
    have f := sub x a
    have g := sub y b
    obtain ⟨i,d,e⟩ := enough x (mem _ f) y (mem _ g) ⟨k,bad⟩
    exact (compat_exact ..).mp (h _ f _ g) i d e
  refine ⟨combineRows xs o,?_⟩
  intro r b
  obtain ⟨x,f,g⟩ := c _ b
  exact ⟨x,f,merged xs o coh x (List.mem_filter.mpr ⟨mem _ g,decide_eq_true g⟩)⟩

theorem all_tests (rs : List (Row)) :
    joint rs ↔ Nonempty (Outcome K V) ∧ ∀ ks, inspect ks rs = true := by
  constructor
  · intro h
    exact ⟨⟨h.choose⟩,fun ks => necessary ks _ h⟩
  rintro ⟨full,test⟩
  obtain ⟨ks,_,enough⟩ := finiteKeys (rs.bind id)
  exact sufficient ks rs full enough (test ks)

end Obligations.Audit.BookEliminate
