import Obligations.DebtAssumptionDefences
import Obligations.Consistency

namespace Obligations.Audit.AssumedDefenceConsistency
open DebtAssumption Consistency
open Surety (Moment)

structure History (K P I : Type) where
  file : File K P I
  counter : ClaimTransfer.Claim K P I
  state : Running K P file.debt.claim.quantity
  decision : Decision
  start : Moment

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

private def supported (h : History K P I) (cut known : Moment) : Prop :=
  h.file.atTime cut known = .ok (h.state,h.decision) ∧ h.decision.mode = .replacement ∧
  h.decision.effective = some h.start ∧ h.file.agreement.ref.original ≠ h.file.agreement.ref.incoming ∧
  h.counter.creditor = h.file.agreement.ref.original

private def available (h : History K P I) (g : Objection K P) (cut : Moment) : Bool :=
  let r := h.file.agreement.ref
  g.contract == r.contract && g.debt == r.debt && g.creditor == r.creditor && !cut.before g.arose &&
    match g.basis with
    | .common => true
    | .individual p => p == r.incoming || (p == r.original && g.arose.before h.start)
    | .unpaidForAssumption | .commercialGift => false

theorem objections (h : History K P I) (g : Objection K P) (cut known : Moment) (valid : supported h cut known) :
    h.file.canInvoke h.file.agreement.ref.incoming g cut known = .ok (available h g cut) := by
  obtain ⟨state,mode,start,_,_⟩ := valid
  unfold File.canInvoke available
  simp [state,mode,start,Mode.owesOriginal,Mode.owesIncoming,bind,Except.bind,pure,Except.pure]
  by_cases ref : g.contract = h.file.agreement.ref.contract <;> simp [ref] <;>
    by_cases debt : g.debt = h.file.agreement.ref.debt <;> simp [debt] <;>
    by_cases creditor : g.creditor = h.file.agreement.ref.creditor <;> simp [creditor] <;>
    cases clock : cut.before g.arose <;> cases g.basis <;> simp [clock]
  rfl

theorem old_claim (h : History K P I) (n : Nat) (effect : Bool) (cut known : Moment) (valid : supported h cut known) :
    let r := h.file.agreement.ref
    let intact := fun why => SetoffReview.mk why h.state.account.remaining h.counter.quantity
    h.file.setoff r.original h.counter n effect cut known = .ok (intact .notADebtor) ∧
    h.file.setoff r.incoming h.counter n effect cut known = .ok (intact .belongsToAnother) := by
  obtain ⟨state,mode,_,diff,owner⟩ := valid
  have neq : (h.file.agreement.ref.original == h.file.agreement.ref.incoming) = false := by simpa using diff
  simp [File.setoff,state,mode,Mode.owesOriginal,Mode.owesIncoming,owner,neq,diff,bind,Except.bind,pure,Except.pure]

inductive Conclusion where
  | objection (v : Except Problem Bool)
  | former (v : Except Problem SetoffReview)
  | incoming (v : Except Problem SetoffReview)

def model (K P I : Type) [DecidableEq K] [DecidableEq P] [DecidableEq I] :
    Model (History K P I) Unit (Nat × Bool) (Objection K P) Conclusion ((Objection K P → Bool) × Nat × Nat) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := o.1 = (fun g => available a.history g a.cut) ∧
    o.2 = (a.history.state.account.remaining,a.history.counter.quantity)
  derives a rule g f := let h := a.history
    let r := h.file.agreement.ref
    match f with
    | .objection v => v = h.file.canInvoke r.incoming g a.cut a.knownThrough
    | .former v => v = h.file.setoff r.original h.counter rule.1 rule.2 a.cut a.knownThrough
    | .incoming v => v = h.file.setoff r.incoming h.counter rule.1 rule.2 a.cut a.knownThrough
  satisfies o g f := match f with
    | .objection v => v = .ok (o.1 g)
    | .former v => v = .ok ⟨.notADebtor,o.2.1,o.2.2⟩
    | .incoming v => v = .ok ⟨.belongsToAnother,o.2.1,o.2.2⟩
  gap _ _ := False

theorem defence_realizable : JointlyRealizable (model K P I) := by
  intro a valid
  refine ⟨(_,_,_),⟨rfl,rfl⟩,?_⟩
  intro rule g f law
  cases f with
  | objection v => exact law.trans (objections _ _ _ _ valid)
  | former v => exact law.trans (old_claim _ _ _ _ _ valid).1
  | incoming v => exact law.trans (old_claim _ _ _ _ _ valid).2

theorem defence_compatible : Compatible (model K P I) := joint_implies_compatible _ defence_realizable

end Obligations.Audit.AssumedDefenceConsistency
