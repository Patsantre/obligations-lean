import Audit.BookSellerReview
import Audit.WarrantyClaims
import Lean
open Lean Meta Elab Tactic in
/-- Expose only the next pending operation inside nested Except binds. -/
elab "exposeLedger" : tactic => do
  liftMetaTactic1 fun g => do
    let rec expose (fuel : Nat) (e : Expr) : MetaM Expr := do
      let fuel+1 := fuel | return e
      if e.isAppOf ``Obligations.ClaimTransfer.Warranty.creditLoss then return e
      if e.isAppOf ``Obligations.ClaimTransfer.Warranty.Loss.allocateRefund then return e
      let t ← whnf e
      if t.getAppFn.constName? == some `Except.map.match_1 then
        let args := t.getAppArgs
        let x ← expose fuel args[3]!
        return mkAppN t.getAppFn (args.set! 3 x)
      return t
    let target ← g.getType
    let some (_, lhs, rhs) := target.eq? | throwError "expected equality"
    g.change (← mkEq (← expose 12 lhs) rhs)
namespace Obligations.Audit.BookSeller
open Surety BookFill BookFill.ChargeTests ClaimTransfer Warranty BookEarlySale
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

structure Claim where
  actual : Nat
  usual : Nat
  overlap : Nat
  returned : Nat
  compensated : Nat
  deriving DecidableEq, Repr

abbrev Records := Remedies String String Unit
abbrev Pay := Entry String (Restored String String Unit)

def cost (x : Claim) : Loss String Unit :=
  ⟨defect,(),⟨6,4⟩,x.actual,x.usual,x.overlap⟩

def expense (x : Claim) : Entry String (Loss String Unit) :=
  ⟨"поставка","расход",⟨6,3⟩,cost x⟩

def giveBack (x : Claim) : Pay :=
  ⟨"поставка","возврат",⟨6,5⟩,⟨.price,"П","Ф",(),x.returned,none⟩⟩

def redress (x : Claim) : Pay :=
  ⟨"поставка","возмещение",⟨6,6⟩,⟨.damage "расход","П","Ф",(),x.compensated,none⟩⟩

def records (paid : Bool) (x : Claim) : Records :=
  {deal := enteredIV.rival,version := enteredIV.rival,right := "поставка",seller := "П",buyer := "Ф",
   currency := (),completeThrough := endDate,
   assessment := if paid then some ⟨defect,⟨6,3⟩,⟨6,4⟩,.attributed 400⟩ else none,
   losses := [expense x],restored := if paid || x.returned != 0 then [giveBack x,redress x] else [redress x]}

def bill (d : Distribution) (paid : Bool) (x : Claim) :=
  (inspectSale d 1 paid none).recovery (records paid x) endDate endDate

def allowed (paid : Bool) (x : Claim) :=
  x.overlap ≤ x.actual - x.usual ∧ x.overlap ≤ received paid ∧
  x.returned ≤ received paid ∧ x.compensated ≤ x.actual - x.usual - x.overlap

def net (paid : Bool) (x : Claim) : Recovery Unit :=
  ⟨some (),received paid - x.returned,(),(cost x).increment - x.compensated⟩

def evaluate (paid : Bool) (x : Claim) : Except Warranty.Problem (Recovery Unit) := do
  let _ ← (cost x).allocateRefund (some ()) (received paid)
  if x.compensated > (cost x).increment then throw .settlement
  if x.returned > received paid then throw .settlement
  return net paid x

def settle (x : Claim) := creditLoss [("расход",(⟨6,3⟩,(cost x).increment))] [] "расход" ⟨6,6⟩ x.compensated

theorem settleEq (x : Claim) :
    settle x = if x.compensated > (cost x).increment then .error .settlement else .ok [("расход",x.compensated)] := by
  change (do
    if false || decide (0+x.compensated > (cost x).increment) then throw Problem.settlement
    return [("расход",0+x.compensated)]) = _
  simp
  split <;> rfl

theorem paidEq (d : Distribution) (x : Claim) (h : rulingAt d 1 true none = .ok second) :
    bill d true x = evaluate true x := by
  unfold rulingAt at h
  unfold bill
  simp only [Case.recovery,h,opening]
  exposeLedger
  unfold evaluate
  cases a : (cost x).allocateRefund (some ()) 400 with
  | error z =>
    erw [a]
    rfl
  | ok l =>
    erw [a]
    exposeLedger
    have b := settleEq x
    unfold settle at b
    erw [b]
    by_cases bad : x.compensated > (cost x).increment
    · simp only [bad,if_true]
      rfl
    simp only [bad,if_false]
    simp only [Nat.zero_add]
    rfl

theorem unpaidEq (d : Distribution) (x : Claim) (h : rulingAt d 1 false none = .ok second) :
    bill d false x = evaluate false x := by
  unfold rulingAt at h
  unfold bill
  simp only [Case.recovery,h,opening]
  exposeLedger
  unfold evaluate
  cases a : (cost x).allocateRefund (some ()) 0 with
  | error z =>
    erw [a]
    rfl
  | ok l =>
    erw [a]
    rcases x with ⟨u,v,w,_|r,c⟩
    · exposeLedger
      have b := settleEq ⟨u,v,w,0,c⟩
      unfold settle at b
      erw [b]
      by_cases bad : c > (cost ⟨u,v,w,0,c⟩).increment
      · simp only [bad,if_true]
        rfl
      simp only [bad,if_false]
      rfl
    · by_cases bad : c > (cost ⟨u,v,w,r+1,c⟩).increment
      · simp only [bad,if_true]
        rfl
      simp only [bad,if_false,received,Bool.false_eq_true,Nat.succ_pos,if_true]
      rfl

theorem evalOk (paid : Bool) (x : Claim) (r : Recovery Unit) :
    evaluate paid x = .ok r ↔ allowed paid x ∧ r = net paid x := by
  unfold evaluate allowed
  cases a : (cost x).allocateRefund (some ()) (received paid) with
  | error z =>
    suffices ¬(x.overlap ≤ x.actual - x.usual ∧ x.overlap ≤ received paid) by
      change Except.error z = Except.ok r ↔ _
      exact ⟨by intro h; contradiction,fun h => False.elim (this ⟨h.1.1,h.1.2.1⟩)⟩
    rintro ⟨h,j⟩
    have eq := (Loss.allocateRefund_exact (cost x) (some ()) (received paid) (received paid-x.overlap)).mpr
      ⟨h,fun _ => rfl,Nat.sub_add_cancel j⟩
    rw [eq] at a
    contradiction
  | ok l =>
    obtain ⟨h,_,le⟩ := (Loss.allocateRefund_exact ..).mp a
    have p : x.overlap ≤ received paid := le ▸ Nat.le_add_left _ _
    change x.overlap ≤ x.actual-x.usual at h
    by_cases b : x.compensated > (cost x).increment <;>
      by_cases c : x.returned > received paid <;>
      simp only [b,c,if_true,if_false]
    all_goals
      first | change Except.error Problem.settlement = Except.ok r ↔ _
            | change Except.ok (net paid x) = Except.ok r ↔ _
      simp only [cost,Loss.increment] at b
      simp [h,p,eq_comm] <;> omega

end Obligations.Audit.BookSeller
