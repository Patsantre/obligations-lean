import Audit.BookPromisePaper
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

variable [DecidableEq P]
set_option maxHeartbeats 1200000

theorem review_iff (d : Document K P) : independent d ↔ complete d := by
  by_cases k : d.issuerKind = .other
  · simp [independent,complete,other d k,k]
  by_cases bad : d.writing.medium = .oral ∨ d.writing.reliableTerms = false
  · rw [independent,writing d k bad]
    rcases bad with a|a <;> simp [complete,a]
  have hw : ¬ (decide (d.writing.medium = .oral) || !d.writing.reliableTerms) = true := by
    simpa using bad
  have tag : ∃ t, d.issuerKind.independentKind = some t := by
    cases e : d.issuerKind <;> first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨t,kind⟩ := tag
  have ident : (d.beneficiary.orElse (fun _ => none)) = d.beneficiary := by cases d.beneficiary <;> rfl
  have conflict : d.beneficiary.any (fun named => (none : Option P).any (· != named)) = false :=
    by cases d.beneficiary <;> rfl
  simp at bad
  simp only [independent,complete,Document.review,kind,ident,conflict,hw,if_false,
    Bool.false_eq_true,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw,
    k,bad.1,bad.2,not_false_eq_true,true_and]
  cases d.guarantor
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  rename_i guarantor
  cases a : (d.writing.authenticatedIssuer != some guarantor)
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  rotate_left
  · simp [k,bad,show d.writing.authenticatedIssuer ≠ some guarantor by simpa using a]
  have auth : d.writing.authenticatedIssuer = some guarantor := by simpa using a
  simp only [ne_eq,k,bad,not_false_eq_true,auth,true_and]
  cases d.issueDate
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  cases d.principal
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  cases d.beneficiary
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  rename_i issued p b
  simp
  cases same : (decide (guarantor = p) || decide (guarantor = b) || decide (p = b))
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  rotate_left
  · simp at same
    simp
    intro x y z
    simp_all
  simp at same
  simp only [same.1.1,same.1.2,same.2,not_false_eq_true,true_and]
  cases d.secured
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  cases d.quantity
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  cases d.validity
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  cases d.callEvent
  all_goals conv => lhs; arg 1; ext z; lhs; whnf
  · simp
  simp

end Obligations.Audit.BookPromise
