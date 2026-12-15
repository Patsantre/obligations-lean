import Audit.BookRevaluationPost

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)
open WireTransferParagraphs

def row (x : Entry K B L) (day : Nat) : Row := ⟨day,x.side,x.amount⟩

def assess (a : Position) (x : Entry K B L) (day : Nat) :
    Assessment (WireConsistency.History (frame s a) B L) WireConsistency.Reading :=
  ⟨⟨snapshot w a,x.wire,w.address,x.side,x.amount⟩,⟨day,0⟩,⟨day,0⟩,reading r⟩

def agrees (a : Position) (x : Entry K B L) (day : Nat) (z : Position) :=
  let v := assess w r a x day
  let pay := paymentCase v x.fee day
  let line := DesignatedTransferParagraphs.statement pay.history
  Witness bank v (bankResult v) ∧
  Witness DesignatedTransferParagraphs.model pay line ∧
  (bankResult v).debts = some (z.debts x.side,z.debts (other x.side)) ∧
  line.transfer.result.remaining = z.debts x.side ∧
  line.transfer.result.unapplied + a.surplus x.side = z.surplus x.side ∧
  line.transfer.debit = x.amount + x.fee

theorem bank_step (a : Position) (x : Entry K B L) (day : Nat) (z : Position)
    (date : legalDay x.wire (reading r) = some (some day))
    (ok : settled w r f a (row x day) z) : agrees w r a x day z := by
  let v := assess w r a x day
  have clock : v.knownThrough.before v.cut = false := by simp [v,assess,Moment.before]
  obtain ⟨bw,_,pw,debts,_⟩ := posted_joint v x.fee day clock date (Nat.le_refl _)
  have different : x.side ≠ other x.side := by cases x.side <;> decide
  have hi := preserved w a x.side
  have ho := preserved w a (other x.side)
  have left : (DesignatedTransferParagraphs.statement (paymentCase v x.fee day).history).transfer.result =
      settle w a (row x day) := by
    simp [DesignatedTransferParagraphs.statement,paymentCase,v,assess,hi.1,hi.2.1,settle,row]
  have selected : (settle w a (row x day)).remaining = z.debts x.side := by
    rw [ok.2.1]
    simp [settle,update,row]
  have rest : v.history.opening.debt (other v.history.side) = z.debts (other x.side) := by
    rw [ok.2.1]
    simp [v,assess,ho.1,update,row,different]
  refine ⟨bw,pw,?_,congrArg Settlement.remaining left |>.trans selected,?_,rfl⟩
  · rw [left,selected,rest] at debts
    exact debts
  · change (DesignatedTransferParagraphs.statement (paymentCase v x.fee day).history).transfer.result.unapplied +
      a.surplus x.side = z.surplus x.side
    rw [left,Nat.add_comm]
    unfold settle
    rw [(lastInLine ..).2]
    exact ok.2.2.2.2.1.symm

end Obligations.Audit.BookRevaluation
