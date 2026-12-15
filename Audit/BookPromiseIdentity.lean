import Audit.BookPromiseReview
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

variable [DecidableEq P]

theorem named (d : Document K P) (p : P) (h : d.beneficiary = some p) :
    d.review (some p) = d.review := by
  simp [Document.review,h,Option.any,Option.orElse]

theorem conflict (d : Document K P) (a b : P) (h : d.beneficiary = some a) (e : b ≠ a) :
    d.review (some b) = .error .conflictingBeneficiary := by
  simp [Document.review,h,e,Option.any,bind,Except.bind,throw,MonadExceptOf.throw]

theorem supplement (d : Document K P) (p : P) (h : d.beneficiary = none) :
    d.review (some p) = ({d with beneficiary := some p} : Document K P).review := by
  simp [Document.review,h,Option.any,Option.orElse]

theorem dispatch [DecidableEq K] (d : Document K P) (req : Request K P) (sent : Dispatch K P)
    (missing : d.beneficiary = none)
    (doc : sent.document = d.id) (issuer : d.guarantor = some sent.fromParty)
    (g : req.guarantor = sent.fromParty) (p : d.principal = some req.principal)
    (s : d.secured = some req.secured) (time : req.onDay ≤ sent.onDay)
    (date : ∀ t, d.issueDate = some t → t ≤ sent.onDay)
    (address : req.beneficiary = sent.toParty) :
    (¬ independent d) ∧
    ((∃ t, d.reviewWithDispatch req sent = .ok (.independent t)) ↔
      complete {d with beneficiary := some sent.toParty}) := by
  constructor
  · simp [review_iff,complete,missing]
  have ok : d.issueDate.any (fun t => decide (sent.onDay < t)) = false := by
    cases e : d.issueDate with
    | none => rfl
    | some t => simp [Option.any,Nat.not_lt_of_ge (date t e)]
  rw [← review_iff]
  simp [independent,Document.reviewWithDispatch,doc,issuer,g,p,s,Nat.not_lt_of_ge time,ok,
    address,bind,Except.bind,pure,Except.pure,supplement d _ missing]

end Obligations.Audit.BookPromise
