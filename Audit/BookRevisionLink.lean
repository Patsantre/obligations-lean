import Audit.BookRevisionHistory
namespace Obligations.Audit.BookRevision
open IndependentGuarantee IndependentGuarantee.Variation
variable {K P A : Type}

open BookAutonomy (Line direct key day)
variable {g : Terms K P} [DecidableEq K]

theorem same_permission (s : State K P) (t known : Moment) (h : s.external t = some g)
    (ok : ∀ r ∈ s.revisions, byTime r.atTime t = true → affects (offset (P := P)) r.change = true →
      consent s t known r = true) :
    ∃ i, s.internal t known = some i ∧ i.assignedSetoff = g.assignedSetoff := by
  have eq := agreed offset s t known ok
  rw [h] at eq
  cases e : s.internal t known <;> rw [e] at eq
  · cases eq
  exact ⟨_,rfl,(Option.some.inj eq).symm⟩


theorem direct_after [DecidableEq P] (s : State K P) (t known : Moment)
    (h : s.external t = some g)
    (ok : ∀ r ∈ s.revisions, byTime r.atTime t = true → affects (offset (P := P)) r.change = true →
      consent s t known r = true) (l : Line g) :
    BookAutonomy.passes none l ↔
      ∃ i, s.internal t known = some i ∧ i.assignedSetoff.permits (key l) = true := by
  obtain ⟨i,hi,eq⟩ := same_permission s t known h ok
  simp [BookAutonomy.passes_iff,hi,eq,direct]

def grant : State String String :=
  {initial := BookPromise.promise,
   revisions := [⟨"р",⟨14,2⟩,.setoff .anyFromPrincipal,.laterDemands⟩]}

theorem changed_permission :
    (grant.external ⟨14,2⟩).map Terms.assignedSetoff = some .anyFromPrincipal ∧
    (grant.internal ⟨14,2⟩ ⟨16,1⟩).map Terms.assignedSetoff = some .prohibited :=
  ⟨rfl,rfl⟩

end Obligations.Audit.BookRevision
