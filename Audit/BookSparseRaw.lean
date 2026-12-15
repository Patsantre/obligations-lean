import Audit.BookSparseChain
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

structure Raw (Id Party T : Type) [DecidableEq Id] [DecidableEq Party] where
  payment : ConsecutivePayments Id Party
  cut : Moment
  day : Nat
  filings : Lawsuits Id Party
  tag : Field → T

variable (x : Raw Id Party T)

def produced (out : PostedPayments Id Party) (a b amount : Nat) (e : Episode T) :=
  x.payment.post = .ok out ∧ due x.payment x.payment.opening = .ok a ∧
  due x.payment (first x.payment) = .ok b ∧ b ≤ a ∧
  x.payment.suretyPayment.day ≤ x.cut.day ∧ x.cut.day ≤ x.day ∧
  out.file.collectiblePrincipal x.day x.payment.demand none x.payment.imputation = .ok amount ∧
  e.s = stages x.payment out a b x.cut x.day amount (summaryOf out x.cut x.day x.filings) ∧
  e.tag = x.tag

def parse : Option (Episode T) := do
  let out ← x.payment.post.toOption
  let a ← (due x.payment x.payment.opening).toOption
  let b ← (due x.payment (first x.payment)).toOption
  let n ← (out.file.collectiblePrincipal x.day x.payment.demand none x.payment.imputation).toOption
  if h : b ≤ a ∧ x.payment.suretyPayment.day ≤ x.cut.day ∧ x.cut.day ≤ x.day then
    some ⟨stages x.payment out a b x.cut x.day n (summaryOf out x.cut x.day x.filings),
      x.tag,h.1,(summary_ok ..).2⟩
  else none

theorem parse_exact (e : Episode T) :
    parse x = some e ↔ ∃ out a b n, produced x out a b n e := by
  constructor
  · intro h
    unfold parse at h
    cases run : x.payment.post with
    | error err => simp [run,Except.toOption,bind,Option.bind] at h
    | ok out =>
      cases one : due x.payment x.payment.opening with
      | error err => simp [run,one,Except.toOption,bind,Option.bind] at h
      | ok a =>
        cases two : due x.payment (first x.payment) with
        | error err => simp [run,one,two,Except.toOption,bind,Option.bind] at h
        | ok b =>
          cases now : out.file.collectiblePrincipal x.day x.payment.demand none x.payment.imputation with
          | error err => simp [run,one,two,now,Except.toOption,bind,Option.bind] at h
          | ok n =>
            simp only [run,one,two,now,Except.toOption,bind,Option.bind] at h
            split at h
            · rename_i good
              cases Option.some.inj h
              exact ⟨out,a,b,n,run,one,two,good.1,good.2.1,good.2.2,now,rfl,rfl⟩
            contradiction
  rintro ⟨out,a,b,n,run,one,two,small,seq,ended,now,st,t⟩
  simp only [parse,run,one,two,now,Except.toOption,bind,Option.bind,dif_pos (And.intro small
    (And.intro seq ended)),Option.some.injEq]
  cases e
  cases st
  cases t
  rfl
end Payments
end Obligations.Audit.BookFill.Sparse
