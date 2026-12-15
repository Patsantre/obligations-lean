import Audit.BookOrderMixedInterAgainstPoolOrder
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
structure LineData (P A : Type) where
  plan : PlanData P A
  out : Setoff.Result P

structure ReportData (P A : Type) where
  final : State P
  lines : List (LineData P A)

abbrev Line (P : Type) := LineData P (Output P)
abbrev Report (P : Type) := ReportData P (Output P)

variable (b : Batch P) (mode : AssignedSetoff.Reading) (c : Clock)
inductive Trace : State P → List (Request P) → Report P → Prop
  | nil (w) : Trace w [] ⟨w,[]⟩
  | step {w q qs p l last ls}
      (ready : prepare (request b q mode c) = some p)
      (run : post p w = .ok l) (ok : valid p w l)
      (rest : Trace (push p w l) qs ⟨last,ls⟩) :
      Trace w (q :: qs) ⟨last,⟨p,l⟩ :: ls⟩

def run : State P → List (Request P) → Option (Report P)
  | w,[] => some ⟨w,[]⟩
  | w,q :: qs => do
    let p ← prepare (request b q mode c)
    let l ← (post p w).toOption
    if !checkBalances p w l then none else
    let z ← run (push p w l) qs
    return ⟨z.final,⟨p,l⟩ :: z.lines⟩

theorem run_exact (w : State P) (qs : List (Request P)) (z : Report P) :
    run b mode c w qs = some z ↔ Trace b mode c w qs z := by
  constructor
  · intro h
    induction qs generalizing w z with
    | nil =>
      simp only [run,Option.some.injEq] at h
      subst z; exact .nil _
    | cons q qs ih =>
      cases e : prepare (request b q mode c) with
      | none => simp [run,e] at h
      | some p =>
        cases g : post p w with
        | error => simp [run,e,g,Except.toOption] at h
        | ok l =>
          cases k : checkBalances p w l with
          | false => simp [run,e,g,Except.toOption,k] at h
          | true =>
            cases t : run b mode c (push p w l) qs with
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

def initial : State P := ⟨(baseBook b).records,[],[]⟩

def covered (z : Report P) :=
  ∀ q ∈ b.requests, guardKey (request b q mode c) z.final.journal = true

def explains (z : Report P) :=
  complete b = true ∧ ordered b c (sort b c b.requests) = true ∧
  Trace b mode c (initial b) (sort b c b.requests) z ∧ covered b mode c z

def execute : Option (Report P) := do
  let qs := sort b c b.requests
  if !complete b || !ordered b c qs then none else
  let z ← run b mode c (initial b) qs
  if b.requests.all (fun q => guardKey (request b q mode c) z.final.journal) then some z else none

theorem execute_exact (z : Report P) :
    execute b mode c = some z ↔ explains b mode c z := by
  cases h : run b mode c (initial b) (sort b c b.requests) with
  | none => simp [execute,h,explains,← run_exact]
  | some y =>
    cases a : complete b <;> cases o : ordered b c (sort b c b.requests) <;>
      simp [execute,h,a,o,explains,← run_exact,covered,List.all_eq_true]
    exact ⟨fun ⟨k,e⟩ => ⟨e,e ▸ k⟩,fun ⟨e,k⟩ => ⟨e.symm ▸ k,e⟩⟩
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
