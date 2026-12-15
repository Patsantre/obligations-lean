import Audit.BookOrderCompactLocal
import Audit.BookOrderSearch
namespace Obligations.Audit.FiniteConsistency

open Consistency BookFill.Sales.Timed.OrderAudit
variable {I Q A : Type} [DecidableEq I] (options : I → List A) (base : A)

def assign (i : I) (v : A) (f : I → A) := fun j => if j = i then v else f j
def enumerate : List I → List (I → A)
  | [] => [fun _ => base]
  | i :: ids =>
    let tail := enumerate ids
    (options i).bind fun v => tail.map (assign i v)

theorem legal (ids : List I) (f : I → A) (h : f ∈ enumerate options base ids) :
    ∀ i ∈ ids, f i ∈ options i := by
  induction ids generalizing f with
  | nil => simp
  | cons i ids ih =>
    rw [enumerate] at h
    obtain ⟨v,m,k⟩ := (Composition.member_bind ..).mp h
    obtain ⟨g,n,rfl⟩ := List.mem_map.mp k
    intro j p
    by_cases e : j = i
    · subst j; simpa [assign] using m
    rw [assign,if_neg e]
    exact ih g n _ ((List.mem_cons.mp p).resolve_left e)

theorem complete (ids : List I) (f : I → A) (h : ∀ i ∈ ids, f i ∈ options i) :
    ∃ g ∈ enumerate options base ids, agreesOn ids f g := by
  induction ids with
  | nil => exact ⟨_,.head _,by simp [agreesOn]⟩
  | cons i ids ih =>
    obtain ⟨g,m,k⟩ := ih (fun j e => h j (.tail _ e))
    rw [enumerate]
    refine ⟨assign i (f i) g,(Composition.member_bind ..).mpr
      ⟨_,h i (.head _),List.mem_map_of_mem _ m⟩,?_⟩
    intro j n
    by_cases e : j = i
    · simp [e,assign]
    rw [assign,if_neg e]
    exact k j ((List.mem_cons.mp n).resolve_left e)

variable (keys : Q → List I) (test : Q → (I → A) → Bool)
def run (ids : List I) (qs : List Q) :=
  (enumerate options base (distinct (ids ++ scope keys qs))).any fun g => qs.all fun q => test q g

theorem run_exact (same : supported (fun q f => test q f = true) keys) (ids : List I) (qs : List Q) :
    run options base keys test ids qs = true ↔ limited options (fun q f => test q f = true) keys ids qs := by
  simp only [run,List.any_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨g,m,k⟩
    exact ⟨g,fun i n => legal options base _ g m i ((member ..).mpr n),k⟩
  rintro ⟨f,h,p⟩
  obtain ⟨g,m,e⟩ := complete options base (distinct (ids ++ scope keys qs)) f
    (fun i n => h i ((member ..).mp n))
  exact ⟨g,m,fun q n => same q f g (fun i j => e i ((member ..).mpr
    (List.mem_append_of_mem_right _ (inScope keys qs q n i j)))) (p q n)⟩

end Obligations.Audit.FiniteConsistency
