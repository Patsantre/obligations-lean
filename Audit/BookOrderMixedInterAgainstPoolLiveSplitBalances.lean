import Audit.BookOrderMixedInterAgainstPoolLiveSplitRun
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
def accounting (w : Sheet P) (c : Change P) :=
  let y := effect w c
  amount c.source y + c.units = amount c.source w ∧
  match c.target with
  | .owner b => amount b y = c.units + amount b w ∧ y.past = w.past ∧
      ∀ p, p ≠ c.source → p ≠ b → owned p y.lots = owned p w.lots
  | .extinguish .. => size (y.past.map Mark.part) = c.units + size (w.past.map Mark.part) ∧
      ∀ p, p ≠ c.source → owned p y.lots = owned p w.lots

theorem accounts (w : Sheet P) (c : Change P) (ok : precise w c) : accounting w c := by
  obtain ⟨a,n,d⟩ := c
  cases d with
  | owner b =>
    obtain ⟨_,cap,diff⟩ := ok
    change n ≤ amount a w at cap
    obtain ⟨x,y,z⟩ := shares w a n b diff
    rw [Nat.min_eq_right cap] at y
    exact ⟨(congrArg (· + n) x).trans (Nat.sub_add_cancel cap),y,rfl,z⟩
  | extinguish k t id =>
    obtain ⟨_,cap,_⟩ := ok
    change n ≤ amount a w at cap
    obtain ⟨x,y,z⟩ := paid w a n k t id
    rw [Nat.min_eq_right cap] at y
    exact ⟨(congrArg (· + n) x).trans (Nat.sub_add_cancel cap),y,z⟩

def explained (f : Price P) (e : Entry P × Change P) :=
  ∃ w, readEvent f w e.1 = some e.2 ∧ precise w e.2 ∧ accounting w e.2

theorem postings (f : Price P) {r z : Record P} {xs : List (Entry P)}
    (h : Trace f r xs z) (v : ∀ e ∈ r.log, explained f e) :
    ∀ e ∈ z.log, explained f e := by
  induction h with
  | nil => exact v
  | step _ exec _ ih =>
    apply ih
    intro e m
    cases List.mem_cons.mp m with
    | inr past => exact v e past
    | inl eq =>
      subst e
      have ok := exactEvent _ _ _ _ exec
      exact ⟨_,exec,ok,accounts _ _ ok⟩

theorem uniqueUnits (w : Sheet P) {face : Nat} (h : sound face w)
    (a b : P) (diff : a ≠ b) (u : Nat) :
    hits u (owned a w.lots) + hits u (owned b w.lots) + hits u (w.past.map Mark.part) ≤ 1 := by
  have x := partition a w.lots (hits u) rfl (hitsAppend u)
  have y := partition b (others a w.lots) (hits u) rfl (hitsAppend u)
  rw [ownOthers,if_neg (Ne.symm diff)] at y
  have v := h.2 u
  rw [allParts,hitsAppend] at v
  split at v <;> omega
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
