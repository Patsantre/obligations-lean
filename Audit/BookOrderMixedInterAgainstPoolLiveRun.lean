import Audit.BookOrderMixedInterAgainstPoolLiveStep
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
structure Report (P : Type) where
  final : Carry P
  lines : List (Line P)

variable (b : Batch P) (mode : AssignedSetoff.Reading) (c : Clock)
inductive HistoryTrace : Carry P → List (Request P) → Report P → Prop
  | nil (w) : HistoryTrace w [] ⟨w,[]⟩
  | step {w q qs p l last ls}
      (ready : prepare (request b q mode c) w = some p)
      (run : post p.plan w.core = .ok l) (ok : admissible p.plan w.core p.cursor l)
      (rest : HistoryTrace (push p.plan w l) qs ⟨last,ls⟩) :
      HistoryTrace w (q :: qs) ⟨last,⟨p.plan,l⟩ :: ls⟩

def run : Carry P → List (Request P) → Option (Report P)
  | w,[] => some ⟨w,[]⟩
  | w,q :: qs => do
    let p ← prepare (request b q mode c) w
    let l ← (post p.plan w.core).toOption
    if !checkBalances p.plan w.core p.cursor l then none else
    let z ← run (push p.plan w l) qs
    return ⟨z.final,⟨p.plan,l⟩ :: z.lines⟩

theorem run_exact (w : Carry P) (qs : List (Request P)) (z : Report P) :
    run b mode c w qs = some z ↔ HistoryTrace b mode c w qs z := by
  constructor
  · intro h
    induction qs generalizing w z with
    | nil =>
      simp only [run,Option.some.injEq] at h
      subst z; exact .nil _
    | cons q qs ih =>
      cases e : prepare (request b q mode c) w with
      | none => simp [run,e] at h
      | some p =>
        cases g : post p.plan w.core with
        | error => simp [run,e,g,Except.toOption] at h
        | ok l =>
          cases k : checkBalances p.plan w.core p.cursor l with
          | false => simp [run,e,g,Except.toOption,k] at h
          | true =>
            cases t : run b mode c (push p.plan w l) qs with
            | none => simp [run,e,g,Except.toOption,k,t] at h
            | some y =>
              cases y
              simp [run,e,g,Except.toOption,k,t] at h
              subst z
              exact .step e g ((balances_exact ..).mp k) (ih _ _ t)
  intro h
  induction h with
  | nil => rfl
  | step ready step ok _ ih => simp [run,ready,step,Except.toOption,(balances_exact ..).mpr ok,ih]

def initial : Carry P := ⟨Pool.initial b,fun _ => []⟩

def covered (z : Report P) :=
  ∀ q ∈ b.requests, guardKey (request b q mode c) z.final.core.journal = true

def explains (z : Report P) :=
  complete b = true ∧ ordered b c (Pool.sort b c b.requests) = true ∧
  HistoryTrace b mode c (initial b) (Pool.sort b c b.requests) z ∧ covered b mode c z

def execute : Option (Report P) := do
  let qs := Pool.sort b c b.requests
  if !complete b || !ordered b c qs then none else
  let z ← run b mode c (initial b) qs
  if b.requests.all (fun q => guardKey (request b q mode c) z.final.core.journal) then some z else none

theorem execute_exact (z : Report P) :
    execute b mode c = some z ↔ explains b mode c z := by
  cases h : run b mode c (initial b) (Pool.sort b c b.requests) with
  | none => simp [execute,h,explains,← run_exact]
  | some y =>
    cases a : complete b <;> cases o : ordered b c (Pool.sort b c b.requests) <;>
      simp [execute,h,a,o,explains,← run_exact,covered,List.all_eq_true]
    exact ⟨fun ⟨k,e⟩ => ⟨e,e ▸ k⟩,fun ⟨e,k⟩ => ⟨e.symm ▸ k,e⟩⟩

end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
