import Audit.BookCashBank
import Audit.BookBankRegistered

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

open IndependentGuarantee.GuarantorLiability (Award Interest)
variable (bank : BookBank.Contract P) (rates : Interest) (t : ClosingResult P) (v : Award String P)

def bankPosted (l : BookBank.Ledger P) : Bool :=
  decide (0 < BookBank.charged l) &&
  ((BookBank.exposure l false).toOption == some (some (BookBank.scheduled l false))) &&
  ((BookBank.exposure l true).toOption == some (some (BookBank.scheduled l true)))

private theorem ok_iff {E α : Type} (q : Except E α) (a : α) :
    q.toOption = some a ↔ q = .ok a := by
  cases q <;> simp [Except.toOption]

theorem posted_iff (l : BookBank.Ledger P) :
    bankPosted l = true ↔ 0 < BookBank.charged l ∧
      ∀ posted, BookBank.exposure l posted = .ok (some (BookBank.scheduled l posted)) := by
  simp only [bankPosted,Bool.and_eq_true,beq_iff_eq,ok_iff,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨pos,lo,hi⟩ => ⟨pos,fun b => by cases b; exact lo; exact hi⟩,
    fun ⟨pos,both⟩ => ⟨pos,both false,both true⟩⟩

def runBank : Option (ClosingResult P × Award String P) := do
  let base ← runClosing g p a z days r ev qs ds c x e u m mode h k f
  let l := bankLedger p c h bank base
  if bankPosted l then
    let award ← (BookBank.damages l rates).toOption
    return (base,award)
  else none

private theorem combine {α β E : Type} (old : Option α) (test : α → Bool)
    (report : α → Except E β) (a : α) (b : β) :
    (do let x ← old
        if test x then
          let y ← (report x).toOption
          return (x,y)
        else none : Option (α × β)) = some (a,b) ↔
      old = some a ∧ test a = true ∧ report a = .ok b := by
  cases old with
  | none => simp [bind,Option.bind]
  | some t =>
    cases h₁ : test t <;> cases h₂ : report t <;>
      simp [bind,Option.bind,h₁,h₂,Except.toOption,pure] <;> intros <;> subst_vars <;> simp_all

theorem bank_computed :
    runBank g p a z days r ev qs ds c x e u m mode h k f bank rates = some (t,v) ↔
      runClosing g p a z days r ev qs ds c x e u m mode h k f = some t ∧
      bankPosted (bankLedger p c h bank t) = true ∧
      BookBank.damages (bankLedger p c h bank t) rates = .ok v :=
  combine _ (fun base => bankPosted (bankLedger p c h bank base))
    (fun base => BookBank.damages (bankLedger p c h bank base) rates) t v

def bankChecks :=
  let l := bankLedger p c h bank t
  BookBank.evidence l j.incoming ∧
  IndependentGuarantee.Termination.position (BookBank.file l true) l.contract.request (BookBank.cut l) =
    .ok (BookBank.position l) ∧
  BookBank.observed l (BookBank.start l) (.suspended (BookBank.bankRight l) (BookBank.resume l)) ∧
  BookBank.observed l (BookBank.resume l) (.payAfterHold (BookBank.bankRight l)) ∧
  BookBank.separate l v

theorem bank_certified (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    bankLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v ↔ runBank g p a z days r ev qs ds c x e u m mode h k f bank rates = some (t,v) ∧ bankChecks p c h j bank t v := by
  rw [bank_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v ok iso ready,bank_computed,posted_iff]
  constructor
  · rintro ⟨base,ev,pos,pay,term,one,two,read,same⟩
    exact ⟨⟨base,⟨pos,pay⟩,read⟩,ev,term,one,two,same⟩
  · rintro ⟨⟨base,⟨pos,pay⟩,read⟩,ev,term,one,two,same⟩
    exact ⟨base,ev,pos,pay,term,one,two,read,same⟩

theorem bank_none (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j)
    (missing : runBank g p a z days r ev qs ds c x e u m mode h k f bank rates = none) :
    ¬ ∃ d award, bankLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates d award := by
  rintro ⟨d,award,yes⟩
  have read := ((bank_certified g p a z days r ev qs ds c x e u m mode h k j early f bank rates d award ok iso ready).mp yes).1
  rw [missing] at read
  contradiction

end Obligations.Audit.BookCash
