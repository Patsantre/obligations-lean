import Audit.BookCoupledActual
import Audit.BookProjectionPatterns
import Audit.BookGroundRestrictions
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I K : Type} {V : K → Type}

def matchesOn (ks : List K) (o : Outcome K V) (f : Report K V) :=
  ∀ k ∈ ks, ∀ v, f k = some v → o k = v

def same (ks : List K) (o w : Outcome K V) := ∀ k ∈ ks, o k = w k

def permits (ks : List K) (ps : List (Report K V)) (o : Outcome K V) :=
  ∃ f ∈ ps, matchesOn ks o f

theorem projection (ks : List K) (ps : List (Report K V)) (o : Outcome K V) :
    permits ks ps o ↔ ∃ w, same ks w o ∧ describes ps w := by
  constructor
  · rintro ⟨f,m,h⟩
    refine ⟨fill f o,?_,f,m,extends_fill _ _⟩
    intro k a
    cases e : f k with
    | none => simp [fill,e]
    | some v => simp [fill,e,h k a v e]
  rintro ⟨w,g,f,m,h⟩
  exact ⟨f,m,fun k a v e => (g k a).symm.trans (h k v e)⟩

theorem remove (ks : List K) (k : K) (m : k ∈ ks) :
    ∃ us : List K, us.length < ks.length ∧ ∀ j ∈ ks, j = k ∨ j ∈ us := by
  induction ks with
  | nil => cases m
  | cons i ks ih =>
    cases m with
    | head => exact ⟨ks,by simp,fun _ h => List.mem_cons.mp h⟩
    | tail _ h =>
      obtain ⟨us,a,f⟩ := ih h
      refine ⟨i::us,Nat.succ_lt_succ a,?_⟩
      intro j g
      cases g with
      | head => exact .inr (.head _)
      | tail _ b => exact (f j b).imp_right (fun z => .tail _ z)

def region (ks free : List K) (base o : Outcome K V) :=
  ∀ k ∈ ks, k ∉ free → o k = base k

theorem shrink (ks free : List K) (base u : Outcome K V)
    (a : region ks free base u) (f : Report K V) (bad : ¬matchesOn ks u f)
    (w : Outcome K V) (b : region ks free base w) (good : matchesOn ks w f) :
    ∃ us : List K, us.length < free.length ∧
      ∀ o, region ks free base o → matchesOn ks o f → region ks us w o := by
  have ex : ∃ k ∈ ks, ∃ v, f k = some v ∧ u k ≠ v := by
    apply Classical.byContradiction
    intro no
    exact bad (fun k m v e => Classical.byContradiction fun d => no ⟨k,m,v,e,d⟩)
  obtain ⟨k,m,v,e,d⟩ := ex
  have hit : k ∈ free := Classical.byContradiction fun z =>
    d ((a k m z).trans ((b k m z).symm.trans (good k m v e)))
  obtain ⟨us,l,h⟩ := remove free k hit
  refine ⟨us,l,?_⟩
  intro o g r j mem off
  by_cases u : j ∈ free
  · have eq := (h j u).resolve_right off
    subst j
    exact (r k m v e).trans (good k m v e).symm
  exact (g j mem u).trans (b j mem u).symm

end Obligations.Audit.BookSpectrum
