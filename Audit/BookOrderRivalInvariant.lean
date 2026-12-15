import Audit.BookOrderRivalTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority

variable (c : Case P) (path : DebtPath P)

theorem amounts {v : BookFill.Review P} {out : Report P}
    (h : reconciled c v out) (link : connected c v path) :
    out.left = path.amount ∧ out.left + out.discharged = (primary c).units := by
  obtain ⟨_,_,_,_,_,_,left⟩ : boundary c v out path := by
    have e := (path_exact c v out path h).mpr link
    unfold continues boundary at e
    unfold boundary
    exact of_decide_eq_true e
  obtain ⟨_,_,_,x,_,a,eq⟩ := h
  have bal := a.2.2.2.2.2.2.2.2.2.1
  rw [a.1] at bal
  exact ⟨left,(congrArg (fun r : Report P => r.left + r.discharged) eq).symm.trans bal⟩

theorem invariant {v w : BookFill.Review P} {x y : Report P}
    (hx : reconciled c v x) (lx : connected c v path)
    (hy : reconciled c w y) (ly : connected c w path) :
    x.risk = y.risk ∧ x.left = y.left ∧ x.discharged = y.discharged := by
  have first := Option.some.inj (Except.ok.inj (hx.2.2.1.symm.trans hy.2.2.1))
  obtain ⟨a,b⟩ := amounts c path hx lx
  obtain ⟨d,e⟩ := amounts c path hy ly
  exact ⟨first,a.trans d.symm,by omega⟩

open ChargeTests BookSanctionTests
variable (delta : Observed) (f : Policy String)
local notation "DS" => sample delta true true

theorem forced105 (v : BookFill.Review String) (out : Report String)
    (ok : whole DS f one [()] (fun _ => v) (fun _ => out) (fun _ => continued)) :
    out.risk = (report 150).risk ∧ out.left = 350 ∧ out.discharged = 250 := by
  have h := example105 delta f
  exact invariant (source DS f ()) continued (ok.2.1 ()) (ok.2.2.2 ())
    (h.2.1 ()) (h.2.2.2 ())

theorem single_credit (n : Nat)
    (ok : whole DS f one [()] (fun _ => proofAt n) (fun _ => report n) (fun _ => continued)) :
    n = 150 := by
  have paid : 100 + n = 250 := (forced105 delta f _ _ ok).2.2
  omega

theorem credit_exact (n : Nat) :
    auditPath (eventFile policy delta true true).journal (receipts true) one [()]
      (fun _ => enteredIV) (fun _ => proofAt n) (fun _ => report n) (fun _ => continued) =
      some true ↔ n = 150 := by
  let chosenPolicy : Policy String := fun _ => none
  rw [path105 DS chosenPolicy one [()] (fun _ => enteredIV) _ _ _
    (sample_filed delta true true chosenPolicy) (by intro i; cases i; simp)
    (by intro i; cases i; rfl) (aligned_example delta chosenPolicy)]
  exact ⟨single_credit delta chosenPolicy n,fun e => e.symm ▸ example105 delta chosenPolicy⟩
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
