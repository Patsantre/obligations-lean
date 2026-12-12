import Obligations.EarnestSettlement
import Obligations.Consistency

namespace Obligations.Audit.EarnestConsistency
open EarnestMoney EarnestMoney.Settlement Consistency
open Surety (Moment)

structure History (K P : Type) where
  file : File K P
  issued : Moment
  paid : Nat
  giverBroke : Bool
  loss : Nat

private def counts (h : History K P) (known : Moment) := h.paid != 0 && h.file.evidence.meaningAt known == .earnest

private def settle (h : History K P) (q : Qualification K P) : Option (Distribution × Nat) :=
  if q.security.isSome then
    let award := (Penalty.Decision.mk q.paid q.paid q.paid).compensation .offset h.loss
    some (distribute h.giverBroke q.paid q.paid award.penalty,award.damages)
  else none

private def legal (h : History K P) (out : Option (Distribution × Nat)) : Prop :=
  ∃ d loss, out = some (d,loss) ∧
    d.retainedAsSanction + d.returnCapital = h.paid ∧
    d.retainedAsSanction + d.additionalSanction = h.paid ∧
    d.retainedAsSanction = (if h.giverBroke then h.paid else 0) ∧
    d.retainedAsSanction + d.additionalSanction + loss = max h.paid h.loss

variable [DecidableEq K] [DecidableEq P]
private def ready (h : History K P) (known : Moment) : Prop :=
  known.before h.issued = false ∧ h.file.giver ≠ h.file.taker ∧ h.file.purpose = .price ∧
    ∃ rows, h.file.book h.issued = .ok rows ∧ (h.file.issued rows).foldl (fun n r => n+r.amount) 0 = h.paid

inductive Finding (K P : Type) where
  | recorded (q : Qualification K P)
  | secured | ordinaryAdvance | noTransfer
  | settlement (o : Option (Distribution × Nat))

def model : Model (History K P) Unit Unit Unit (Finding K P)
    (Qualification K P × Option (Distribution × Nat)) where
  admissible a := ready a.history a.cut
  possible a o := let h := a.history
    o.1.paid = h.paid ∧ (if counts h a.cut then legal h o.2 else o.2 = none)
  derives a _ _ result := let h := a.history
    match result with
    | .recorded q => h.file.assessThrough h.issued a.cut = .ok q
    | .secured => counts h a.cut = true
    | .ordinaryAdvance => h.paid ≠ 0 ∧ h.file.evidence.meaningAt a.cut ≠ .earnest
    | .noTransfer => h.paid = 0
    | .settlement v => ∃ q, h.file.assessThrough h.issued a.cut = .ok q ∧ settle h q = v
  satisfies o _ result := match result with
    | .recorded q => o.1 = q
    | .secured => o.1.kind = .earnest ∧ o.2.isSome = true
    | .ordinaryAdvance => o.1.kind = .advance ∧ o.2 = none
    | .noTransfer => o.1.kind = .noPayment ∧ o.2 = none
    | .settlement v => o.2 = v
  gap _ _ := False

theorem earnest_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a ⟨ordered,parties,purpose,rows,book,sum⟩
  let h := a.history
  have run := h.file.priceAssessment h.issued a.cut rows h.paid ordered book sum parties purpose
  let q : Qualification K P := ⟨if h.paid = 0 then .noPayment else if counts h a.cut then .earnest else .advance,
    h.paid,h.file.evidence.writtenAt a.cut,if counts h a.cut then some h.file.contract else none,
    if counts h a.cut then some ⟨h.file.contract,h.file.giver,h.file.taker,.price,.both⟩ else none⟩
  change h.file.assessThrough h.issued a.cut = .ok q at run
  refine ⟨(q,settle h q),⟨rfl,?_⟩,?_⟩
  · change if counts h a.cut then legal h (settle h q) else settle h q = none
    cases c : counts h a.cut with
    | false => simp [settle,q,c]
    | true =>
      simp only [if_true]
      refine ⟨distribute h.giverBroke h.paid h.paid h.paid,h.loss-h.paid,?_,?_,?_,?_,?_⟩
      · simp [settle,q,c,Penalty.Decision.compensation]
      all_goals cases side : h.giverBroke <;>
        simp [distribute,Penalty.Decision.compensation,q,c,side] <;> omega
  · intro _ _ f rule
    cases f with
    | recorded v => exact Except.ok.inj (run.symm.trans rule)
    | secured =>
      change counts h a.cut = true at rule
      have positive : h.paid ≠ 0 := by intro zero; simp [counts,zero] at rule
      change q.kind = _ ∧ (settle h q).isSome = true
      simp [q,settle,positive,rule]
    | ordinaryAdvance =>
      change h.paid ≠ 0 ∧ h.file.evidence.meaningAt a.cut ≠ .earnest at rule
      change q.kind = _ ∧ settle h q = none
      simp [q,settle,counts,rule.1,rule.2]
    | noTransfer =>
      change h.paid = 0 at rule
      change q.kind = _ ∧ settle h q = none
      simp [q,settle,counts,rule]
    | settlement v =>
      obtain ⟨other,ok,assigned⟩ := rule
      exact (Except.ok.inj (run.symm.trans ok)) ▸ assigned

theorem earnest_compatible : Compatible (model (K := K) (P := P)) := joint_implies_compatible _ earnest_realizable

end Obligations.Audit.EarnestConsistency
