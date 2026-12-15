import Audit.BookCashEstate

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
variable (b : Running K P out.due) (v : Decision) (h : Estate K P)

def succession (ans : Except StatutoryDebt.Issue (StatutoryDebt.Balance P Nat)) :=
  shifted g p a z days r ev qs ds c x e out u choice breach effect risk b v ∧
  v.mode = .replacement ∧ datedEstate g p c x u h ∧
  inheritedLaw g p a r c out u b h ∧ estateBalance g p a r c out u b h = ans ∧
  ∀ last, ans = .ok last →
    last.afterPayments ≤ b.account.remaining ∧
    (∀ n, last.recoverable = some n → n ≤ last.afterPayments) ∧
    soldBalance g p days + out.discharged + creditedAfter out b +
      (b.account.remaining - last.afterPayments) + last.afterPayments =
      (a.debts p.tender.contract).principal

def estateRun := do
  let (state,d) ← evaluateShift g p a z days r ev qs ds c x e out u choice breach effect risk
  if d.mode = Mode.replacement ∧ datedEstate g p c x u h then
    some (state,d,estateBalance g p a r c out u state h)
  else none

theorem estate_exact (ok : inputs g p a z days)
    (ans : Except StatutoryDebt.Issue (StatutoryDebt.Balance P Nat)) :
    estateRun g p a z days r ev qs ds c x e out u choice breach effect risk h = some (b,v,ans) ↔
      succession g p a z days r ev qs ds c x e out u choice breach effect risk b v h ans := by
  have spec : estateRun g p a z days r ev qs ds c x e out u choice breach effect risk h = some (b,v,ans) ↔
      evaluateShift g p a z days r ev qs ds c x e out u choice breach effect risk = some (b,v) ∧
        v.mode = .replacement ∧ datedEstate g p c x u h ∧ estateBalance g p a r c out u b h = ans := by
    unfold estateRun
    cases evaluateShift g p a z days r ev qs ds c x e out u choice breach effect risk with
    | none => simp [bind,Option.bind]
    | some pair =>
      obtain ⟨state,d⟩ := pair
      simp only [bind,Option.bind]
      constructor
      · intro read
        split at read
        · rename_i guard
          cases read
          exact ⟨rfl,guard.1,guard.2,rfl⟩
        · contradiction
      · rintro ⟨eq,mode,dates,rfl⟩
        cases eq
        simp [mode,dates]
  rw [spec,evaluate_exact g p a z days r ev qs ds c x e out u choice breach effect risk ok]
  constructor
  · rintro ⟨prior,mode,dates,rfl⟩
    refine ⟨prior,mode,dates,estate_read g p a r c x out u b h prior.2.1 dates,rfl,?_⟩
    intro last read
    obtain ⟨le,cap⟩ := StatutoryDebt.Case.balanceBound (estateFile g p a r c out u b h)
      h.cut h.known (fun _ n => n) last read
    change last.afterPayments ≤ b.account.remaining at le
    refine ⟨le,cap,?_⟩
    have sum := prior.2.2.2.2.2.2.2
    omega
  · rintro ⟨prior,mode,dates,_,read,_⟩
    exact ⟨prior,mode,dates,read⟩

theorem estate_registered : Paragraphs.Specializes (StatutoryDebtConsistency.model K P Unit Nat)
    (Paragraphs.entry ⟨.succession,14⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

end Obligations.Audit.BookCash
