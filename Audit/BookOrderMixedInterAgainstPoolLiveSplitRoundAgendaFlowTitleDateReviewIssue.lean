import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateCash
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
namespace Review
inductive Issue where
  | input
  | calendar
  | sale (id : String)
  | source (id : String)
  | terms (id : String)
  | timing (id : String)
  | notice (id : String)
  | unresolved
  | finding (id : String)
  | cap (id : String)
  | remittance (id : String)
  deriving DecidableEq, Repr

def permits (p : P) (x : Advice P) :=
  x.advice.notifiedPayee == p || x.advice.mayAlsoPay == some p

def divided (p : P) (xs : List (Advice P)) :=
  xs.any (permits p) && xs.any (fun x => !(permits p x))

theorem divided_exact (p : P) (xs : List (Advice P)) :
    divided p xs = true ↔
      (∃ x ∈ xs, permits p x = true) ∧ (∃ y ∈ xs, permits p y = false) := by
  simp [divided,List.any_eq_true]

variable (f : CaseFile P) (c : Clock)

def why (w : Journal P) (i : Nat) (x : Funds.Transfer P) : Issue :=
  let o := select f x
  match w.stock (paymentKey x,o.parent) with
  | none => .source x.id
  | some a =>
    if x.id != o.id || x.units == 0 || a.units < x.units || x.sender == o.actual then .terms x.id
    else if o.actual = a.holder then .unresolved
    else match advice f c (c (Flow.tag (i,.send x))) (paymentKey x) a.path with
      | none => .timing x.id
      | some xs => if divided o.actual xs then .notice x.id else .unresolved

def reason (w : Journal P) : Row P → Issue
  | .sale d => .sale d.deed.id
  | .act (i,.send x) => why f c w i x
  | _ => .unresolved

def conflict (w : Journal P) (i : Nat) (x : Funds.Transfer P) :=
  let o := select f x
  ∃ a, w.stock (paymentKey x,o.parent) = some a ∧ x.id = o.id ∧ 0 < x.units ∧
    x.units ≤ a.units ∧ x.sender ≠ o.actual ∧ o.actual ≠ a.holder ∧
    ∃ xs, advice f c (c (Flow.tag (i,.send x))) (paymentKey x) a.path = some xs ∧
      (∃ u ∈ xs, permits o.actual u = true) ∧ (∃ v ∈ xs, permits o.actual v = false)

theorem notice_exact (w : Journal P) (i : Nat) (x : Funds.Transfer P) (id : String) :
    why f c w i x = .notice id ↔ x.id = id ∧ conflict f c w i x := by
  let o := select f x
  cases h : w.stock (paymentKey x,o.parent) with
  | none => simp [why,conflict,h,o]
  | some a =>
    simp only [why,conflict,h]
    simp only [Option.some.injEq,← divided_exact]
    split
    · rename_i bad
      constructor
      · intro e; contradiction
      rintro ⟨_,u,eq,j,pos,le,ne,_⟩
      subst u
      simp [j,Nat.ne_of_gt pos,Nat.not_lt.mpr le,ne] at bad
    rename_i good
    simp at good
    split
    · rename_i direct
      simp [direct]
    rename_i notDirect
    cases t : advice f c (c (Flow.tag (i,.send x))) (paymentKey x) a.path with
    | none => simp [t]
    | some xs =>
      simp only [t,Option.some.injEq]
      simp [good.1.1.1,good.1.2,good.2,Nat.pos_of_ne_zero good.1.1.2,notDirect]
      split <;> simp_all [o]
end Review
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
