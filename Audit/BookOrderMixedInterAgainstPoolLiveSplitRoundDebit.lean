import Audit.BookOrderMixedInterAgainstPoolLiveSplitIndependent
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
def span (ps : Parts) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => 0 < hits (lo+n) ps && span ps lo n

theorem span_hit (ps : Parts) (lo n u : Nat) (h : span ps lo n = true)
    (bounds : lo ≤ u ∧ u < lo+n) : 0 < hits u ps := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp [span] at h
    by_cases e : u = lo+n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

def covers (ps : Parts) (x : Portion) :=
  inside x ps || span ps x.lo (x.hi-x.lo)

theorem covered (ps : Parts) (x : Portion) (h : covers ps x = true)
    (u : Nat) (m : x.has u = true) : 0 < hits u ps := by
  simp [covers,List.all_eq_true] at h
  rcases h with i|g
  · exact insideHit x ps i u m
  simp [Portion.has] at m
  exact span_hit _ _ _ _ g (by omega)

variable (a : P) (t : Moment)
def debit (w : Sheet P) (m : Setoff.Match) : Option (Sheet P) :=
  let ps := owned a w.lots
  let x := m.passivePart
  let rest := exclude x ps
  if 0 < m.units ∧ covers ps x = true ∧ size rest + m.units = size ps then
    some (distribute w a [x] rest (.extinguish .offset t m.declaration))
  else none

def loss (w y : Sheet P) (n : Nat) :=
  amount a y + n = amount a w ∧
  size (flatten y.lots) + n = size (flatten w.lots) ∧
  ∀ b, b ≠ a → owned b y.lots = owned b w.lots

theorem exactDebit {w y : Sheet P} {m : Setoff.Match} {n : Nat}
    (v : sound n w) (h : debit a t w m = some y) :
    sound n y ∧ loss a w y m.units := by
  unfold debit at h
  dsimp only at h
  split at h
  · rename_i ok
    obtain ⟨_,cover,eq⟩ := ok
    cases Option.some.inj h
    have p := partition a w.lots size rfl sizeAppend
    have num : size [m.passivePart] = m.units := by simp [size,Setoff.Match.passivePart]; omega
    constructor
    · constructor
      · have val := v.1
        simp only [allParts,distribute,flatten,List.map_append,recorded,sizeAppend] at val ⊢
        omega
      intro u
      rw [← v.2 u]
      have cnt := partition a w.lots (hits u) rfl (hitsAppend u)
      have bound := v.2 u
      have le : m.passivePart.lo ≤ m.passivePart.hi := Nat.le_add_right ..
      simp only [allParts,distribute,flatten,List.map_append,recorded,hitsAppend,excludeHits _ le,hits] at bound ⊢
      cases e : m.passivePart.has u with
      | false => simp; omega
      | true =>
        have pos := covered _ _ cover _ e
        simp; split at bound <;> omega
    refine ⟨?_,?_,?_⟩
    · simpa [amount,distribute,owned,ownOthers] using eq
    · simp only [distribute,flatten,sizeAppend]; omega
    intro b ne
    simp [distribute,owned,ownOthers,ne,Ne.symm ne]
  contradiction
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
