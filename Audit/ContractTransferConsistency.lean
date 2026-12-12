import Obligations.ContractPosition
import Obligations.Consistency

namespace Obligations.Audit.ContractTransferConsistency
open ContractTransfer Consistency
open Surety (Moment)

structure History (K P I : Type) where
  book : Case K P I
  formation : DebtAssumption.Decision
  signed : Moment

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private def start (h : History K P I) :=
  h.book.agreement.notBefore.elim h.signed (ClaimTransfer.Future.later h.signed)

private def supported (h : History K P I) (cut known : Moment) : Prop :=
  let c := h.book
  c.check cut known = .ok () ∧ c.lease = none ∧ c.agreement.decide c.facts cut known = .ok h.formation ∧
  h.formation.finding = .noConsent ∧ h.formation.agreed = some h.signed ∧ c.retainedRent = [] ∧
  c.severability = none ∧ c.source.duties ≠ [] ∧ cut.before (start h) = false

private def decision (h : History K P I) (known : Moment) : Decision K :=
  let c := h.book
  let separate := (c.invalid.filter (fun e => e.ref == c.agreement.ref && !known.before e.established)).map InvalidTerm.term
  ⟨.invalid,some (start h),(separate ++ c.source.duties.map (fun d => d.source.claim.id)).eraseDups,false⟩

private theorem assessed (h : History K P I) (cut known : Moment) (valid : supported h cut known) :
    h.book.assess cut known = .ok (decision h known) := by
  obtain ⟨check,ordinary,vote,missing,signature,rent,whole,duties,clock⟩ := valid
  exact h.book.withoutConsent _ _ _ _ check ordinary vote missing signature rent whole duties clock

private theorem invalidProposal (p : ClaimTransfer.Proposal K P) (c : ClaimTransfer.Claim K P I)
    (terms : ClaimTransfer.Terms) (when : Moment) (finding : ClaimTransfer.Finding)
    (route : p.route = .agreement true true) (invalid : p.invalidWithContract = true)
    (report : p.atTime c terms when = .ok finding) : finding.passes = false := by
  simp [ClaimTransfer.Proposal.atTime,route,invalid,ClaimTransfer.Route.established,pure,Except.pure] at report
  repeat' first | split at report | (cases report; rfl)

private theorem failedCredit (h : History K P I) (x : Credit K P I) (cut known when : Moment)
    (file : ClaimTransfer.File K P I) (finding : ClaimTransfer.Finding)
    (doc : h.book.creditFile x (some (start h)) cut known true = .ok (some file))
    (report : file.proposal.atTime file.claim file.terms when = .ok finding) :
    finding.passes = false := by
  unfold Case.creditFile at doc
  cases source : x.origin.beforeAgreement h.book.history h.book.agreement.ref.agreement h.book.agreement.ref.incoming cut known with
  | error _ => simp [source,bind,Except.bind,Except.mapError] at doc
  | ok prior =>
    cases prev : prior.file with
    | none => simp [source,prev,bind,Except.bind,Except.mapError,pure,Except.pure] at doc
    | some base =>
      simp [source,prev,bind,Except.bind,Except.mapError,pure,Except.pure] at doc
      subst file
      apply invalidProposal _ _ _ _ _ _ _ report <;> rfl

inductive Finding (K : Type) where
  | legal (d : Except Issue (Decision K))
  | debtor (mode : DebtAssumption.Mode)
  | creditor (f : ClaimTransfer.Finding)

def model (K P I : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] :
    Model (History K P I) Unit Moment Unit (Finding K) (Decision K × DebtAssumption.Mode × Bool) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o.1 = decision a.history a.knownThrough ∧ o.2 = (.originalOnly,false)
  derives a when _ f := let h := a.history
    match f with
    | .legal v => v = h.book.assess a.cut a.knownThrough
    | .debtor mode => ∃ d x, h.book.assess a.cut a.knownThrough = .ok d ∧ x ∈ h.book.source.duties ∧
        mode = (h.book.debtAt d x when).mode
    | .creditor v => ∃ d x file, h.book.assess a.cut a.knownThrough = .ok d ∧ x ∈ h.book.source.credits ∧
        h.book.creditFile x d.disposition a.cut a.knownThrough (d.voidFor x.origin.claim.id) = .ok (some file) ∧
        file.proposal.atTime file.claim file.terms when = .ok v
  satisfies o _ f := match f with
    | .legal v => v = .ok o.1
    | .debtor mode => mode = o.2.1
    | .creditor v => v.passes = o.2.2
  gap _ _ := False

theorem contract_realizable : JointlyRealizable (model K P I) := by
  intro a valid
  have event := assessed a.history a.cut a.knownThrough valid
  refine ⟨(_,_,_),⟨rfl,rfl⟩,?_⟩
  intro when _ f rule
  cases f with
  | legal _ => exact rule.trans event
  | debtor mode =>
    obtain ⟨d,x,read,_,rfl⟩ := rule
    have eq := Except.ok.inj (read.symm.trans event)
    subst d
    change (a.history.book.debtAt _ x when).mode = .originalOnly
    simp [Case.debtAt,decision,Decision.moves,Id.run]
  | creditor v =>
    obtain ⟨d,x,file,read,_,doc,report⟩ := rule
    have eq := Except.ok.inj (read.symm.trans event)
    subst d
    exact failedCredit _ _ _ _ _ _ _ doc report

theorem contract_compatible : Compatible (model K P I) := joint_implies_compatible _ contract_realizable

end Obligations.Audit.ContractTransferConsistency
