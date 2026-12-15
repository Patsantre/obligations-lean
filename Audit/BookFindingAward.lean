import Audit.BookFindingSuccess
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

variable (f : IndependentGuarantee.Variation.File Key Party) (m : Recourse Key Party)
  (d : Dossier Key Party) (asOf : Moment)

theorem precheck_transfer (one two : TermsOf Key Party → Filing Key Party →
    Except Issue (Award Party Key)) (z : Award Party Key)
    (ok : ∀ g raw, one g raw = .ok z → two g raw = .ok z)
    (h : precheck f d asOf one = .ok z) : precheck f d asOf two = .ok z := by
  simp only [precheck,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure] at h ⊢
  repeat' first | exact ok _ _ h | exact h | split at h <;> try contradiction
  all_goals simp_all only [if_true,if_false,if_pos,if_neg,Except.ok.injEq]
  all_goals first | exact ok _ _ h | assumption

theorem award_iff {xs ys : List Finding} (eq : equivalent xs ys) (z : Award Party Key) :
    assess f m {d with findings := xs} asOf = .ok z ↔
    assess f m {d with findings := ys} asOf = .ok z := by
  rw [implementation,implementation]
  exact ⟨precheck_transfer f d asOf _ _ z (fun g raw => evaluate_transfer f m d asOf eq g raw z),
    precheck_transfer f d asOf _ _ z (fun g raw => evaluate_transfer f m d asOf ⟨eq.2,eq.1⟩ g raw z)⟩

theorem result_iff {xs ys : List Finding} (eq : unchanged (actual xs asOf) (actual ys asOf))
    (z : Award Party Key) :
    assess f m {d with findings := xs} asOf = .ok z ↔
    assess f m {d with findings := ys} asOf = .ok z := by
  have rev : unchanged (actual ys asOf) (actual xs asOf) := by
    generalize actual xs asOf = x at *
    generalize actual ys asOf = y at *
    cases x <;> cases y <;> simp only [unchanged] at eq ⊢
    all_goals first | exact eq.symm | exact eq | exact ⟨eq.1.symm,symmetric eq.2⟩
  rw [implementation,implementation]
  exact ⟨precheck_transfer f d asOf _ _ z (fun g raw => evaluate_result f m d asOf eq g raw z),
    precheck_transfer f d asOf _ _ z (fun g raw => evaluate_result f m d asOf rev g raw z)⟩

end Obligations.Audit.BookFinding
