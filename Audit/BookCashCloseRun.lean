import Audit.BookCashClosing

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

variable (k : Bond P)

variable (j : Attempt String P) (early : Refusal)
variable (status : Support) (n : Nat)
variable (last : StatutoryDebt.Balance P Nat)

variable (f : Closing) (first second : Proposal P) (before after : Nat)

def closingOrder :=
  u.journal.all (fun row => row.time.before f.debtorTime) = true ∧
  0 < f.debtorPaid ∧ 0 < f.sent ∧
  first.state.thirdSuretyPayments.isEmpty = true ∧
  second.state.thirdSuretyPayments.isEmpty = true ∧
  first.state.excess = 0

def clean :=
  closingOrder u f first second ∧ closingFacts p c u y k f first second before after ∧
  dischargedByBond p (finalPlan p c u k f) y k ≤ netCredits y

instance cleanDecidable : Decidable (clean p c u y k f first second before after) := by
  unfold clean closingOrder closingFacts
  dsimp only
  infer_instance

abbrev StageResult (P : Type) := Proposal P × Support × Nat
abbrev ClosingResult (P : Type) := StageResult P × StageResult P × StageResult P × StatutoryDebt.Balance P Nat

def finalize (one two three : StageResult P) : Option (StatutoryDebt.Balance P Nat) := do
  let plan := finalPlan p c u k f
  let t := three.1
  let b ← (estateBalance g p a r c (afterOffset t.totals t.posting) plan t.state h).toOption
  if one.2.1 == .incoming && two.2.1 == .incoming &&
    @decide _ (cleanDecidable p c u t k f one.1 two.1 one.2.2 two.2.2) &&
    ((recoveryFile p r c plan h t k b).balances h.cut.day).toOption == some (dualBalance p plan t k b)
  then some b else none

private def collect {α β : Type} (l m r : Option α) (test : α → α → α → Option β) := do
  let a ← l
  let b ← m
  let c ← r
  let d ← test a b c
  return (a,b,c,d)

private theorem collect_exact {α β : Type} (l m r : Option α) (test : α → α → α → Option β)
    (a b c : α) (d : β) :
    collect l m r test = some (a,b,c,d) ↔
      l = some a ∧ m = some b ∧ r = some c ∧ test a b c = some d := by
  cases l with
  | none => simp [collect,bind,Option.bind]
  | some i =>
    cases m with
    | none => simp [collect,bind,Option.bind]
    | some j =>
      cases r with
      | none => simp [collect,bind,Option.bind]
      | some k =>
        cases eq : test i j k <;> simp [collect,bind,Option.bind,pure,eq,and_assoc] <;>
          intros <;> subst_vars <;> simp_all

def runClosing : Option (ClosingResult P) :=
  collect (solveBond g p a z days r ev qs ds c x e u m mode h k) (solveBond g p a z days r ev qs ds c x e (middlePlan p c u f) m mode h k)
    (solveBond g p a z days r ev qs ds c x e (finalPlan p c u k f) m mode h k) (finalize g p a r c u h k f)

private theorem readOk {E α : Type} (r : Except E α) (t : α) :
    r.toOption = some t ↔ r = .ok t := by
  cases r <;> simp [Except.toOption]

theorem closing_read (s₁ s₂ : Support) :
    runClosing g p a z days r ev qs ds c x e u m mode h k f = some ((first,s₁,before),(second,s₂,after),(y,status,n),last) ↔
      s₁ = .incoming ∧ s₂ = .incoming ∧ closingOrder u f first second ∧
      closingFacts p c u y k f first second before after ∧
      threeReads g p a z days r ev qs ds c x e u m mode h y k status n f first second before after ∧
      historyClosed g p a r c (finalPlan p c u k f) h y k last := by
  unfold runClosing
  rw [collect_exact]
  have gate : ∀ (o : Option (StatutoryDebt.Balance P Nat)) (test : StatutoryDebt.Balance P Nat → Bool),
      (o >>= fun b => if test b then some b else none) = some last ↔
        o = some last ∧ test last = true := by
    intro o test
    cases o with
    | none => simp [bind,Option.bind]
    | some t =>
      simp only [bind,Option.bind]
      split <;> simp_all <;> intro eq <;> subst t <;> assumption
  simp only [finalize,gate,readOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    clean,threeReads,historyClosed]
  constructor
  · rintro ⟨l,m,r,read,⟨⟨⟨rfl,rfl⟩,prior,facts,le⟩,balance⟩⟩
    exact ⟨rfl,rfl,prior,facts,⟨l,m,r⟩,read,le,balance⟩
  · rintro ⟨rfl,rfl,prior,facts,⟨l,m,r⟩,read,le,balance⟩
    exact ⟨l,m,r,read,⟨⟨rfl,rfl⟩,prior,facts,le⟩,balance⟩

end Obligations.Audit.BookCash
