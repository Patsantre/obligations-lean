import Audit.BookSharedMatrixSmall
namespace Obligations.Audit.BookSharedMatrix
open BookMatrix PluralObligation Consistency Composition
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n m : Nat}
open BookJointBasis
abbrev Facts := File Fact
abbrev World := File Bool

def take (a b : Fact) := if a = none then b else a
def fuse (a b : Side Fact) : Side Fact :=
  ⟨take a.statute b.statute,take a.clause b.clause,take a.business b.business,
    take a.exception b.exception⟩
def combine (a b : Facts) : Facts :=
  ⟨take a.whole b.whole,fuse a.debt b.debt,fuse a.claim b.claim⟩
def unknown : Side Fact := ⟨none,none,none,none⟩
def merged : List Facts → Facts
  | [] => ⟨none,unknown,unknown⟩
  | a :: qs => combine a (merged qs)

theorem pair (a b : Fact) (v : Bool) (s : agrees a v) (t : agrees b v) :
    agrees (take a b) v ∧ ∀ w, agrees (take a b) w → agrees a w ∧ agrees b w := by
  cases a <;> cases b <;> simp_all [agrees,take]

theorem side (a b : Side Fact) (v : Side Bool) (s : covers a v) (t : covers b v) :
    covers (fuse a b) v ∧ ∀ w, covers (fuse a b) w → covers a w ∧ covers b w := by
  have l := pair _ _ _ s.1 t.1
  have d := pair _ _ _ s.2.1 t.2.1
  have e := pair _ _ _ s.2.2.1 t.2.2.1
  have g := pair _ _ _ s.2.2.2 t.2.2.2
  refine ⟨⟨l.1,d.1,e.1,g.1⟩,?_⟩
  intro w h
  obtain ⟨l1,l2⟩ := l.2 _ h.1
  obtain ⟨d1,d2⟩ := d.2 _ h.2.1
  obtain ⟨e1,e2⟩ := e.2 _ h.2.2.1
  obtain ⟨g1,g2⟩ := g.2 _ h.2.2.2
  exact ⟨⟨l1,d1,e1,g1⟩,⟨l2,d2,e2,g2⟩⟩

def respectsAll (qs : List Facts) (v : World) := ∀ q ∈ qs, consistent q v

theorem combineExact (qs : List Facts) (v : World) (h : respectsAll qs v) :
    consistent (merged qs) v ∧ ∀ w, consistent (merged qs) w → respectsAll qs w := by
  induction qs with
  | nil => simp [merged,unknown,respectsAll,consistent,covers,agrees]
  | cons a qs ih =>
    have s := h a (by simp)
    obtain ⟨t,back⟩ := ih (fun q m => h q (List.mem_cons_of_mem _ m))
    have l := pair _ _ _ s.1 t.1
    have d := side _ _ _ s.2.1 t.2.1
    have e := side _ _ _ s.2.2 t.2.2
    refine ⟨⟨l.1,d.1,e.1⟩,?_⟩
    intro w u
    obtain ⟨l1,l2⟩ := l.2 _ u.1
    obtain ⟨d1,d2⟩ := d.2 _ u.2.1
    obtain ⟨e1,e2⟩ := e.2 _ u.2.2
    intro q m
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨l1,d1,e1⟩
    exact back w ⟨l2,d2,e2⟩ q k

def supportsPair (qs : List Facts) (a b : Regime) :=
  ∃ v, respectsAll qs v ∧ result v = (a,b)

def accepts (q : Facts) (v : World) : Bool := by
  exact @decide (consistent q v) (by unfold consistent covers agrees;infer_instance)

def can (qs : List Facts) (a b : Regime) :=
  let v := candidate (merged qs) a b
  (qs.all fun q => accepts q v) && decide (result v = (a,b))

theorem canExact (qs : List Facts) (a b : Regime) :
    can qs a b = true ↔ supportsPair qs a b := by
  simp only [can,Bool.and_eq_true,List.all_eq_true,accepts,decide_eq_true_eq]
  constructor
  · rintro ⟨u,e⟩
    exact ⟨_,u,e⟩
  rintro ⟨v,h,e⟩
  obtain ⟨s,t⟩ := combineExact qs v h
  exact ⟨t _ (respects _ _ _),(attainable ..).mp ⟨v,s,e⟩⟩

end Obligations.Audit.BookSharedMatrix
