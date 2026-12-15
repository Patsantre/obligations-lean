import Audit.BookFindingLatest
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.Variation
variable (fs : List Finding) (t : Moment)
local notation "Xs" => visible fs t
def accepts (a : Finding) := ∃ z, actual fs t = .ok z ∧ z.knownAt = a.knownAt ∧ same z a

theorem visible_iff (a : Finding) : a ∈ Xs ↔ a ∈ fs ∧ byTime a.knownAt t = true :=
  List.mem_filter

theorem casesAt :
    (Xs = [] ∧ actual fs t = .error .findingUnknown) ∨
    ∃ z, recent (Xs) z ∧
      (actual fs t = .ok z ∧ coherent (Xs) z.knownAt ∨
        actual fs t = .error .conflictingEvidence ∧ ¬ coherent (Xs) z.knownAt) := by
  rw [fold]
  cases Xs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons a xs =>
    obtain ⟨z,m,h⟩ := folded xs a
    change (a::xs = [] ∧ _) ∨ ∃ z, recent (a::xs) z ∧ _
    have eq : (a::xs).foldl advance none = some z := m
    rw [eq]
    refine .inr ⟨z,h,?_⟩
    have ok := consensus (a::xs) z h.1
    cases bad : conflict (a::xs) z with
    | false => exact .inl ⟨by simp [finish,bad],ok.mp bad⟩
    | true => exact .inr ⟨by simp [finish,bad],fun c => Bool.noConfusion (bad.symm.trans (ok.mpr c))⟩

theorem absent : actual fs t = .error .findingUnknown ↔ Xs = [] := by
  rcases casesAt fs t with ⟨h,e⟩|⟨z,h,⟨e,_⟩|⟨e,_⟩⟩
  · exact iff_of_true e h
  all_goals
    have ne : Xs ≠ [] := by
      intro empty
      have m := h.1
      rw [empty] at m
      cases m
    simp [e,ne]

theorem success (a : Finding) (m : a ∈ Xs) :
    accepts fs t a ↔ recent (Xs) a ∧ coherent (Xs) a.knownAt := by
  rcases casesAt fs t with ⟨h,_⟩|⟨z,h,⟨e,c⟩|⟨e,c⟩⟩
  · rw [h] at m; cases m
  · constructor
    · rintro ⟨b,k,l,_⟩
      cases Except.ok.inj (e.symm.trans k)
      rw [←l]
      exact ⟨⟨m,fun i hi => l ▸ h.2 i hi⟩,c⟩
    rintro ⟨g,_⟩
    have eq := recent_eq h g
    exact ⟨z,e,eq,c z h.1 a m rfl eq.symm⟩
  constructor
  · rintro ⟨_,b,_⟩;rw [e] at b;cases b
  rintro ⟨g,u⟩
  exact (c ((recent_eq g h) ▸ u)).elim

end Obligations.Audit.BookFinding
