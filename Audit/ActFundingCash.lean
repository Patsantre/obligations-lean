import Audit.ActFundingRows

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtCappedHistory CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

variable (resolve : A → I) (a : Case K P I T) (ws : List (Wire K P A))

def share (i : I) (d : Observation) (p : Part K P A) :=
  portion resolve i d .paidPenalty p + portion resolve i d .paidDamages p

def funded (i : I) (t : T) :=
  sum (share resolve i (dates a i t)) (parts (wires a ws))

theorem read_cash (c : Cut K P) (n : Nat) (v : Amounts)
    (ps ds : List (Receipt K P))
    (p : c.file.entries c.cut c.known (· == .paidPenalty) = .ok ps)
    (d : c.file.entries c.cut c.known (· == .paidDamages) = .ok ds)
    (ok : ActPayments.read c n = .ok v) :
    v.cash = sumCredits ps .paidPenalty + sumCredits ds .paidDamages := by
  simp only [ActPayments.read,bind,Except.bind,p,d,pure,Except.pure] at ok
  repeat (first | split at ok | contradiction)
  cases ok
  rfl

theorem actual (i : I) (t : T) (ok : balanced resolve a ws i t = true)
    (out : Answers K I T) (w : Witness (ActPaymentModel.model K P I T) a out)
    (v : Amounts) (someRow : (out i).2 t = some v) : v.cash = funded resolve a ws i t := by
  simp only [balanced,Bool.and_eq_true] at ok
  obtain ⟨hp,hd⟩ := ok
  obtain ⟨ps,p,bp⟩ := aligned resolve i _ _ _ _ hp
  obtain ⟨ds,d,bd⟩ := aligned resolve i _ _ _ _ hd
  have row : validRow (file a i t) (dates a i t) (result a i t out) ((out i).2 t) :=
    w.2 .posting (i,t) _ rfl
  have e := row.1
  rw [someRow] at e
  cases h : (result a i t out).choice with
  | none => rw [h,extract] at e; cases e
  | some n =>
    rw [h,extract] at e
    let c := (dates a i t).fromFile (file a i t).file
    have read : ActPayments.read c n = .ok v := by
      change (ActPayments.read c n).map some = .ok (some v) at e
      cases z : ActPayments.read c n with
      | error => rw [z] at e; contradiction
      | ok x => rw [z] at e; cases e; rfl
    rw [read_cash c n v ps ds p d read,bp,bd]
    exact (ReturnCapacity.add _ _ _).symm

end Obligations.Audit.ActFunding
