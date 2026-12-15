import Audit.BookTraceAll
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace File
variable {r : Profile} {f : Desk.Form Party Bank} (t : File f r)

def replaceOther (n : Nat) : Packet Party Bank := {t.packet with other := n}

theorem projected (n : Nat) : Matches (t.replaceOther n) t.data.result t.start := by
  have h := t.matched
  exact ⟨h.input,h.anchor,h.movable,h.court,h.choice,h.bank,h.observed,h.payments,h.posted,
    h.before,h.after,h.cut,h.day,h.amount,h.terms⟩

theorem generated_other {s : Origin.Source Party r} (h : t.generated s) :
    s.book.other = t.packet.other := by
  obtain ⟨y,ok,rfl⟩ := h
  exact (t.updated y ok).1.other.trans t.other

theorem separation (n : Nat) (diff : n ≠ t.packet.other) :
    Matches (t.replaceOther n) t.data.result t.start ∧
    ∀ {g : Desk.Form Party Bank} (u : File g r), u.packet = t.replaceOther n → ¬u.generated t.start := by
  refine ⟨t.projected n,?_⟩
  intro g u eq old
  have wrong := (u.generated_other old).symm.trans t.other
  rw [eq] at wrong
  exact diff wrong

end File

open Examples
theorem rebuilt_series : reconstructed paperwork (Examples.locked false) sarbash :=
  (no_loss _ _ _).mpr original_series

theorem retained_conflict : ¬reconstructed paperwork (Examples.locked true) sarbash :=
  fun h => original_conflict ((no_loss _ _ _).mp h)

theorem projection_incomplete :
    ∃ (p : Packet String Nat) (v : Result String String) (s : Origin.Source String sarbash),
      Matches p v s ∧ p.other ≠ s.book.other := by
  obtain ⟨ts,_⟩ := rebuilt_series
  let a := ts (15,false)
  exact ⟨_,_,_,a.projected (a.packet.other + 1),by
    rw [a.other]
    exact Nat.succ_ne_self _⟩

end OriginTrace
end Obligations.Audit.BookFill.Intake
