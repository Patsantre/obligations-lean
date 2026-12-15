import Audit.BookOrderEdges
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def construct (ks : List Edge) (f : Relation) :=
  (schedule (requests ks f).length (requests ks f)).map clocked

theorem construct_ok (ks : List Edge) (f : Relation) (ok : possible ks f = true) :
    ∃ r, construct ks f = some r ∧ chronological r ∧ ∀ x ∈ ks, r x = f x := by
  rw [possible,Bool.and_eq_true,List.all_eq_true] at ok
  have yes := ok.2
  cases eq : schedule (requests ks f).length (requests ks f) with
  | none => rw [eq] at yes; contradiction
  | some g =>
    obtain ⟨lin,fit⟩ := sound _ _ _ eq
    refine ⟨clocked g,by rw [construct,eq]; rfl,ordered lin,?_⟩
    rintro ⟨a,b⟩ m
    by_cases tied : a.1 = b.1 ∧ a ≠ b
    · have h := fit (orient f (a,b)) (List.mem_map.mpr
        ⟨(a,b),List.mem_filter.mpr ⟨m,decide_eq_true tied⟩,rfl⟩)
      have same : clocked g (a,b) = g (a,b) := by
        simp [clocked,tied.1,Moment.before]
      rw [same]
      unfold orient at h
      cases z : f (a,b) with
      | false => rw [z] at h; exact reverse lin b a h
      | true => rw [z] at h; exact h
    have forced : a.1 ≠ b.1 ∨ a = b := by
      by_cases e : a = b
      · exact .inr e
      exact .inl (fun h => tied ⟨h,e⟩)
    exact (fixed (ordered lin) (a,b) forced).trans ((of_decide_eq_true (ok.1 _ m)) forced).symm

theorem possible_exact (ks : List Edge) (f : Relation) :
    possible ks f = true ↔ ∃ r, chronological r ∧ ∀ x ∈ ks, r x = f x := by
  constructor
  · intro h
    obtain ⟨r,_,ok,hit⟩ := construct_ok ks f h
    exact ⟨r,ok,hit⟩
  exact fun ⟨r,ok,hit⟩ => agrees ks f r ok hit
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
