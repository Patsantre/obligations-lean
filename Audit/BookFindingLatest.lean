import Audit.BookFindingFold
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.Variation
def recent (xs : List Finding) (a : Finding) :=
  a ∈ xs ∧ ∀ b ∈ xs, byTime b.knownAt a.knownAt = true

theorem time (a b : Moment) : byTime a b = true ↔
    a.day < b.day ∨ (a.day = b.day ∧ a.withinDay ≤ b.withinDay) := by
  simp [byTime,Surety.Moment.before]
  omega

theorem chain {a b c : Moment} (l : byTime a b = true) (r : byTime b c = true) :
    byTime a c = true := by
  rw [time] at *
  omega

theorem recent_eq {xs : List Finding} {a b : Finding} (ha : recent xs a) (hb : recent xs b) :
    a.knownAt = b.knownAt := by
  have ab := (time ..).mp (ha.2 b hb.1)
  have ba := (time ..).mp (hb.2 a ha.1)
  have fst : a.knownAt.day = b.knownAt.day := by omega
  have snd : a.knownAt.withinDay = b.knownAt.withinDay := by omega
  cases h : a.knownAt
  cases k : b.knownAt
  rw [h,k] at fst snd
  simp_all

theorem folded (xs : List Finding) (a : Finding) :
    ∃ b, xs.foldl advance (some a) = some b ∧ recent (a :: xs) b := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a,rfl,.head _,?_⟩
    intro c m
    simp at m
    subst c
    exact (time ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩)
  | cons z xs ih =>
    let u := if a.knownAt.before z.knownAt then z else a
    have step : advance (some a) z = some u := by
      simp [advance,u,Option.all]
      split <;> rfl
    have bounds : u ∈ [a,z] ∧ byTime a.knownAt u.knownAt = true ∧ byTime z.knownAt u.knownAt = true := by
      dsimp only [u]
      split <;> simp [time,Surety.Moment.before] at * <;> omega
    obtain ⟨b,e,m,g⟩ := ih u
    refine ⟨b,by rw [List.foldl_cons,step,e],?_,?_⟩
    · rcases List.mem_cons.mp m with rfl | t
      · simp at bounds
        rcases bounds.1 with e|e <;> simp [e]
      exact .tail _ (.tail _ t)
    intro c mem
    have le := g u (.head _)
    rcases List.mem_cons.mp mem with rfl | t
    · exact chain bounds.2.1 le
    rcases List.mem_cons.mp t with rfl | t
    · exact chain bounds.2.2 le
    exact g _ (.tail _ t)

end Obligations.Audit.BookFinding
