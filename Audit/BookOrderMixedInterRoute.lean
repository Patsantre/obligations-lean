import Audit.BookOrderMixedInterCharge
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
variable (ns : Notices P) (seen : Moment) (b : Ledger P)

inductive Route (r : Relation) : Lines P → Queue P → Lines P → Setoff.Result P → Prop
  | finish {ps out} (good : account b ns seen ps none r out) : Route r ps [] [] out
  | post {ps xs p ys x rows out} (pick : Remove xs p ys) (first : next seen r p ys)
      (step : executed ns b ps p r x) (rest : Route r (ps ++ [(p,x)]) ys rows out) :
      Route r ps xs ((p,x) :: rows) out

abbrev Follow (P : Type) := Lines P → Setoff.Result P → Constraint
def execute : Nat → Lines P → Queue P → Follow P → Constraint
  | 0,ps,_,test => readAtCut b ns seen ps none (fun out => test [] out)
  | n+1,ps,xs,test =>
    anyOf (options xs) fun z =>
      if viable seen z.1 z.2 then
        both (leads z.1 z.2) (debit ns b ps z.1 fun x =>
          execute n (ps ++ [(z.1,x)]) z.2 (fun rows => test ((z.1,x) :: rows)))
      else constant false

theorem execute_exact {r : Relation} (hr : chronological r) (n : Nat) (ps : Lines P) (xs : Queue P)
    (test : Follow P) (len : xs.length = n) :
    (execute ns seen b n ps xs test).run r = true ↔
      ∃ rows out, Route ns seen b r ps xs rows out ∧ (test rows out).run r = true := by
  induction n generalizing ps xs test with
  | zero =>
    cases xs with
    | cons => contradiction
    | nil =>
      rw [execute,read_exact _ _ _ hr]
      constructor
      · rintro ⟨out,yes,k⟩
        exact ⟨[],out,.finish yes,k⟩
      rintro ⟨rows,out,route,pass⟩
      cases route with
      | finish ok => exact ⟨out,ok,pass⟩
      | post pick _ _ _ => cases pick
  | succ n ih =>
    rw [execute,any_exact]
    constructor
    · rintro ⟨⟨p,ys⟩,m,h⟩
      have l := size _ _ _ _ m
      dsimp only at h
      split at h
      · rename_i v
        rw [both,Bool.and_eq_true,debit_exact _ _ _ _ hr] at h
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
      simp only [v,if_true,both,Bool.and_eq_true,debit_exact _ _ _ _ hr]
      exact ⟨lead,x,paid,(ih _ ys (fun rows => test ((p,x) :: rows)) (by omega)).mpr
        ⟨rs,out,rest,pass⟩⟩


def run (n : Nat) (ps : Lines P) (xs : Queue P) (test : Test P) :=
  execute ns seen b n ps xs (fun ls out => constant (test ls out))

theorem run_exact {r : Relation} (hr : chronological r) (n : Nat) (ps : Lines P) (xs : Queue P)
    (test : Test P) (len : xs.length = n) :
    (run ns seen b n ps xs test).run r = true ↔
      ∃ rows out, Route ns seen b r ps xs rows out ∧ test rows out = true := by
  exact execute_exact ns seen b hr n ps xs (fun ls out => constant (test ls out)) len

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
