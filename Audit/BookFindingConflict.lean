import Audit.BookFindingMeaning
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def conflict (known : List Finding) (last : Finding) :=
  known.any (fun f => f.knownAt = last.knownAt && !f.sameConclusion last)

def coherent (known : List Finding) (t : Surety.Moment) :=
  ∀ a ∈ known, ∀ b ∈ known, a.knownAt = t → b.knownAt = t → same a b

theorem conflict_iff (known : List Finding) (last : Finding) :
    conflict known last = true ↔ ∃ f ∈ known, f.knownAt = last.knownAt ∧ ¬ same f last := by
  simp only [conflict,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff,
    Bool.not_eq_true,←same_iff]
  simp

theorem consensus (known : List Finding) (last : Finding) (m : last ∈ known) :
    conflict known last = false ↔ coherent known last.knownAt := by
  constructor
  · intro clean
    have all (a : Finding) (h : a ∈ known) (t : a.knownAt = last.knownAt) : same a last := by
      apply Classical.byContradiction
      intro ne
      have bad := (conflict_iff ..).mpr ⟨a,h,t,ne⟩
      rw [clean] at bad
      cases bad
    intro a ha b hb ta tb
    exact transitive (all a ha ta) (symmetric (all b hb tb))
  intro h
  cases e : conflict known last with
  | false => rfl
  | true =>
    obtain ⟨f,hf,eq,ne⟩ := (conflict_iff ..).mp e
    exact (ne (h f hf last m eq rfl)).elim

theorem tie (known : List Finding) (a b : Finding) (ha : a ∈ known) (hb : b ∈ known)
    (t : a.knownAt = b.knownAt) : conflict known a = conflict known b := by
  have e := consensus known a ha
  rw [t,←consensus known b hb] at e
  cases x : conflict known a <;> cases y : conflict known b <;> simp_all

end Obligations.Audit.BookFinding
