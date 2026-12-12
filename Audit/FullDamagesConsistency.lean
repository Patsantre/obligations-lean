import Obligations.Damages
import Audit.JointComposition

namespace Obligations.Audit.FullDamagesConsistency
open Damages Consistency
open Surety (Moment)

structure History (K P : Type) where
  file : File K P
  property : K
  business : K
  amount : Nat
  trading : Trading
  gain : Nat
  entries : List (Receipt K P)

variable [DecidableEq K] [DecidableEq P]

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let f := h.file
  let established := ClaimTransfer.Statutory.Evidence.decided true known
  h.property ≠ h.business ∧
  f.heads = [⟨h.property,f.ref.occurred,established,.actual (.established h.amount known)⟩,
    ⟨h.business,f.ref.occurred,established,.profit established h.trading⟩] ∧
  f.infringerIncome = some ⟨f.ref.occurred,established,.established h.gain known⟩ ∧
  f.prior404 = [] ∧ f.creditorConduct = [] ∧ f.limitTerms = none ∧
  f.limit = .full ∧ f.penalty = none ∧ cut.before f.ref.occurred = false ∧
  known.before cut = false ∧ f.completeThrough.before cut = false ∧
  f.entries cut known = .ok h.entries

private def restored (h : History K P) := min h.amount (sumCredits h.entries (.restored h.property))
private def lostProfit (h : History K P) := max h.trading.shortfall h.gain
private def unpaid (h : History K P) :=
  h.amount - restored h + lostProfit h - sumCredits h.entries .paidDamages

private theorem valuation (h : History K P) (cut known : Moment) (valid : supported h cut known) :
    h.file.assessLoss h.entries cut known = .ok ⟨h.amount,lostProfit h,restored h,0⟩ := by
  obtain ⟨different,heads,gain,prior,reviews,terms,_,_,occurred,_,_,_⟩ := valid
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  have neq : (h.business == h.property) = false := by simpa using Ne.symm different
  simp [File.assessLoss,File.itemize,heads,gain,prior,reviews,terms,Head.value,Amount.value,
    ClaimTransfer.Statutory.Evidence.atTime,self,occurred,restored,lostProfit,CreditorConduct.select,
    Option.any,Option.bind,List.eraseDups,List.eraseDups.loop,List.forIn,List.forIn.loop,List.contains,List.elem,neq,different,Ne.symm different,
    pure,Except.pure,bind,Except.bind]

private def expected (h : History K P) (pay : K → Nat → A) : Award P A :=
  {actual := h.amount, profit := lostProfit h, restored := restored h, damages := unpaid h,
   damagesDuty := Money.paymentDuty h.file.ref.debtor h.file.ref.creditor (pay h.file.market.currency) (unpaid h)}

theorem full_award (h : History K P) (cut known : Moment) (pay : K → Nat → A) (valid : supported h cut known) :
    h.file.award (some ⟨h.file.ref,.liable⟩) cut known pay = .ok (expected h pay) := by
  have loss := valuation h cut known valid
  obtain ⟨_,_,_,_,_,terms,limit,penalty,occurred,clock,complete,entries⟩ := valid
  simp [File.award,File.actionable,penalty,clock,complete,occurred,Breach.liability,LiabilityFinding.liable,
    entries,loss,File.boundedDamages,terms,limit,Limit.apply,Loss.net,unpaid,expected,
    Option.any,Option.elim,Penalty.DamagesRule.remaining,Money.paymentDuty,pure,Except.pure,bind,Except.bind]

theorem damages_duty_for_balance (h : History K P) (cut known : Moment) (pay : K → Nat → A)
    (valid : supported h cut known) (award : Award P A)
    (read : h.file.award (some ⟨h.file.ref,.liable⟩) cut known pay = .ok award) :
    award.damagesDuty = Money.paymentDuty h.file.ref.debtor h.file.ref.creditor
      (pay h.file.market.currency) award.damages := by
  rw [full_award h cut known pay valid] at read
  cases read
  rfl

inductive Finding (E P A : Type) where
  | award (value : Except E (Award P A))
  | valuation (value : Except E Loss)
  | balance (value : Nat)

def model (K P A : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit (K → Nat → A) (Finding (Issue K) P A) (Loss × Nat) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a o := let h := a.history
    o.1 = ⟨h.amount,lostProfit h,restored h,0⟩ ∧
    o.2 + min (sumCredits h.entries .paidDamages) o.1.net + o.1.restored = h.amount + lostProfit h
  derives a _ pay f := let h := a.history
    match f with
    | .award v => v = h.file.award (some ⟨h.file.ref,.liable⟩) a.cut a.knownThrough pay
    | .valuation v => v = h.file.assessLoss h.entries a.cut a.knownThrough
    | .balance n => n = unpaid h
  satisfies o _ f := match f with
    | .award v => ∃ award, v = .ok award ∧ award.damages = o.2 ∧ award.actual = o.1.actual ∧
        award.profit = o.1.profit ∧ award.restored = o.1.restored ∧ award.penalty = 0 ∧
        award.penaltyDuty = none ∧ (o.2 = 0 ↔ award.damagesDuty = none)
    | .valuation v => v = .ok o.1
    | .balance n => n = o.2
  gap _ _ := False

theorem witness_balance
    (a : Assessment (History K P) Unit) (pay : K → Nat → A)
    (w : Composition.Witness (model K P A) a (loss,balance)) :
    balance = loss.net - sumCredits a.history.entries .paidDamages := by
  have cash := w.2 () pay (.balance _) rfl
  have value : loss = _ := w.1.1
  change _ = balance at cash
  rw [value,← cash]
  simp [Loss.net]
  rfl

theorem file_evidence (a : Assessment (History K P) Unit) (valid : (model K P A).admissible a) :
    a.history.file.completeThrough.before a.cut = false ∧
    a.history.file.entries a.cut a.knownThrough = .ok a.history.entries := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,complete,entries⟩ := valid
  exact ⟨complete,entries⟩

theorem damages_realizable : JointlyRealizable (model K P A) := by
  intro a valid
  let h := a.history
  refine ⟨(⟨h.amount,lostProfit h,restored h,0⟩,unpaid h),⟨rfl,?_⟩,?_⟩
  · have bound : restored h ≤ h.amount := Nat.min_le_left ..
    change unpaid h + min (sumCredits h.entries .paidDamages) (h.amount - restored h + lostProfit h) + restored h = h.amount + lostProfit h
    simp only [unpaid,Loss.net,Nat.sub_zero]
    omega
  · intro _ pay f rule
    cases f with
    | award v =>
      refine ⟨expected h pay,rule.trans (full_award h _ _ pay valid),rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      change unpaid h = 0 ↔ Money.paymentDuty _ _ _ (unpaid h) = none
      by_cases zero : unpaid h = 0 <;> simp [Money.paymentDuty,zero]
    | valuation v => exact rule.trans (valuation h _ _ valid)
    | balance v => exact rule

theorem damages_compatible : Compatible (model K P A) := joint_implies_compatible _ damages_realizable

end Obligations.Audit.FullDamagesConsistency
