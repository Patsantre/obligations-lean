import Audit.BookDispatchComplete
namespace Obligations.Audit.BookDispatch
open IndependentGuarantee IndependentGuarantee.Commencement
open Surety (Moment)
variable {K P : Type}

theorem unique (p : Moment → Prop) (a b : Option Moment)
    (x : earliest p a) (y : earliest p b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some t => exact False.elim (x t y.1)
  | some t =>
    cases b with
    | none => exact False.elim (y t x.1)
    | some u =>
      have tu := x.2 _ y.1
      have ut := y.2 _ x.1
      cases t; cases u
      simp [le] at *
      omega

variable [DecidableEq K] [DecidableEq P]
def outgoing (h : History K P) (p : Parties P) (e : Entry K P) :=
  e.sender = p.issuer && e.recipient != p.issuer &&
    (e.recipient = p.beneficiary || e.recipient = p.principal || h.designated.contains e.recipient) &&
    (e.action = .dispatched || e.action = .handedOver)

theorem unchanged (h j : History K P) (id : K) (p : Parties P) (q : Moment)
    (cut : h.completeThrough = j.completeThrough)
    (eq : ∀ t, seen (pick id q (outgoing h p)) h.entries t ↔
      seen (pick id q (outgoing j p)) j.entries t) :
    h.release id p (.atMoment q) = j.release id p (.atMoment q) := by
  change h.first id (.atMoment q) (outgoing h p) = j.first id (.atMoment q) (outgoing j p)
  rw [computed,computed,cut]
  congr 1
  apply unique (seen (pick id q (outgoing h p)) h.entries)
  · simpa using scan_min (pick id q (outgoing h p)) h.entries (fun _ => False) none (by simp [earliest])
  have e : seen (pick id q (outgoing h p)) h.entries =
      seen (pick id q (outgoing j p)) j.entries := funext fun t => propext (eq t)
  rw [e]
  simpa using scan_min (pick id q (outgoing j p)) j.entries (fun _ => False) none (by simp [earliest])

theorem reorder (h : History K P) (id : K) (p : Parties P) (q : Moment)
    (xs : List (Entry K P)) (same : ∀ e, e ∈ xs ↔ e ∈ h.entries) :
    ({h with entries := xs}).release id p (.atMoment q) = h.release id p (.atMoment q) := by
  apply unchanged {h with entries := xs} h id p q rfl
  intro t
  simp only [seen,same,outgoing]
  rfl

end Obligations.Audit.BookDispatch
