import Audit.BookCashShiftRules

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)
open ClaimTransfer.Priority
variable (x : Contest K P)
variable (e : Receipt K P)
open DebtAssumption
variable (out : Totals) (u : Shift K P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk K P)

def soldBalance := ((days g.horizon.cut.day).debts p.tender.contract).principal

theorem before_shift (prev : verdict g p a z days r ev qs ds c x e choice breach effect risk out) :
    soldBalance g p days + out.due + out.discharged = (a.debts p.tender.contract).principal := by
  obtain ⟨_,known,sale,_,books,⟨j,time⟩,_⟩ := prev
  obtain ⟨_,_,_,_,_,_,b,y,_,_,legal,w,_,preserved,_⟩ := sale
  obtain ⟨doc,v,last,_,_,read,fit⟩ := books
  have eq := Except.ok.inj (read.symm.trans (final_read g p a r ev ds known b y legal w j time))
  subst last
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,left,paid,_,kept⟩ := fit
  have sum := (preserved.2.2.2.2.2 j).1
  unfold soldBalance
  rw [left,paid,kept,Nat.add_comm out.due] at sum
  exact sum

def creditedAfter (b : Running K P out.due) := b.credited.foldr (fun r n => r.2 + n) 0

def shifted (b : Running K P out.due) (v : Decision) :=
  verdict g p a z days r ev qs ds c x e choice breach effect risk out ∧
  orderly g p r c x out u ∧ runShift g p a r c out u = .ok (b,v) ∧
  Witness (DebtAssumptionConsistency.model K P) (debtCase p c u) v ∧
  sideLaw g p a r c out u b v ∧
  (∀ t, v.mode = .replacement → v.effective = some t → objections g p a r c out u b v t) ∧
  creditedAfter out b + b.account.remaining = out.due ∧
  soldBalance g p days + out.discharged + creditedAfter out b + b.account.remaining =
    (a.debts p.tender.contract).principal

theorem continue_shift (prev : verdict g p a z days r ev qs ds c x e choice breach effect risk out)
    (ok : orderly g p r c x out u) (b : Running K P out.due) (v : Decision)
    (read : runShift g p a r c out u = .ok (b,v)) :
    shifted g p a z days r ev qs ds c x e out u choice breach effect risk b v := by
  obtain ⟨w,accounted⟩ := shift_read g p a r c x out u b v ok read
  refine ⟨prev,ok,read,w,side_read g p a r c out u b v read,
    objections_read g p a r c x out u b v ok read,accounted,?_⟩
  have sum := before_shift g p a z days r ev qs ds c x e out choice breach effect risk prev
  change creditedAfter out b + b.account.remaining = out.due at accounted
  omega

def evaluateShift : Option (Running K P out.due × Decision) := do
  let pass ← resolve g p a z days r ev qs ds c x e choice breach effect risk out
  if pass = true ∧ orderly g p r c x out u then (runShift g p a r c out u).toOption else none

theorem evaluate_exact (ok : inputs g p a z days) (b : Running K P out.due) (v : Decision) :
    evaluateShift g p a z days r ev qs ds c x e out u choice breach effect risk = some (b,v) ↔
    shifted g p a z days r ev qs ds c x e out u choice breach effect risk b v := by
  have spec : evaluateShift g p a z days r ev qs ds c x e out u choice breach effect risk = some (b,v) ↔
      resolve g p a z days r ev qs ds c x e choice breach effect risk out = some true ∧
      orderly g p r c x out u ∧ runShift g p a r c out u = .ok (b,v) := by
    unfold evaluateShift
    cases resolve g p a z days r ev qs ds c x e choice breach effect risk out with
    | none => simp [bind,Option.bind]
    | some flag =>
      by_cases good : orderly g p r c x out u <;> cases flag <;>
        cases runShift g p a r c out u <;> simp [good,bind,Option.bind,Except.toOption]
  rw [spec,resolve_exact g p a z days r ev qs ds c x e ok]
  exact ⟨fun ⟨prev,good,read⟩ => continue_shift g p a z days r ev qs ds c x e out u choice breach
    effect risk prev good b v read,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩

end Obligations.Audit.BookCash
