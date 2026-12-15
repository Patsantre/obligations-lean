import Audit.BookOrderMixedInterQueue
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

abbrev Lines (P : Type) := List (Ticket P × Answer)
abbrev Test (P : Type) := Lines P → Setoff.Result P → Bool
variable (ns : Notices P) (seen : Moment)

inductive Route (r : Relation) : Ledger P → Queue P → Lines P → Setoff.Result P → Prop
  | finish {b out} (good : Certified b ns seen r out) : Route r b [] [] out
  | post {b xs p ys x rows out} (pick : Remove xs p ys) (first : next seen r p ys)
      (step : executed ns b p r x) (rest : Route r (write b p.payment x) ys rows out) :
      Route r b xs ((p,x) :: rows) out

def run : Nat → Ledger P → Queue P → Test P → Constraint
  | 0,b,_,test => check b ns seen (acceptResult (test []))
  | n+1,b,xs,test =>
    anyOf (options xs) fun z =>
      if viable seen z.1 z.2 then
        both (leads z.1 z.2) (debit ns b z.1 fun x =>
          run n (write b z.1.payment x) z.2 (fun rows => test ((z.1,x) :: rows)))
      else constant false

theorem run_exact {r : Relation} (hr : chronological r) (n : Nat) (b : Ledger P) (xs : Queue P)
    (test : Test P) (len : xs.length = n) :
    (run ns seen n b xs test).run r = true ↔
      ∃ rows out, Route ns seen r b xs rows out ∧ test rows out = true := by
  induction n generalizing b xs test with
  | zero =>
    cases xs with
    | cons => contradiction
    | nil =>
      rw [run,check_exact]
      constructor
      · rintro ⟨(_|out),yes,k⟩
        · contradiction
        exact ⟨[],out,.finish ((certified ..).mp yes),k⟩
      rintro ⟨rows,out,route,pass⟩
      cases route with
      | finish ok => exact ⟨.ok out,(certified ..).mpr ok,pass⟩
      | post pick _ _ _ => cases pick
  | succ n ih =>
    rw [run,any_exact]
    constructor
    · rintro ⟨⟨p,ys⟩,m,h⟩
      have l := size _ _ _ _ m
      dsimp only at h
      split at h
      · rename_i v
        rw [both,Bool.and_eq_true,debit_exact _ _ _ hr] at h
        obtain ⟨lead,x,paid,tail⟩ := h
        obtain ⟨rows,out,rest,pass⟩ := (ih _ ys (fun rs => test ((p,x) :: rs)) (by omega)).mp tail
        exact ⟨_,out,.post ((options_exact ..).mp m) ((next_exact hr ..).mp ⟨v,lead⟩)
          paid rest,pass⟩
      contradiction
    rintro ⟨rows,out,route,pass⟩
    cases route with
    | finish => contradiction
    | @post _ _ p ys x rs _ pick first paid rest =>
      have m := (options_exact ..).mpr pick
      have l := size _ _ _ _ m
      obtain ⟨v,lead⟩ := (next_exact hr ..).mpr first
      refine ⟨(p,ys),m,?_⟩
      simp only [v,if_true,both,Bool.and_eq_true,debit_exact _ _ _ hr]
      exact ⟨lead,x,paid,(ih _ ys (fun rows => test ((p,x) :: rows)) (by omega)).mpr
        ⟨rs,out,rest,pass⟩⟩

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
