import Audit.JournalIntervals

namespace Obligations.Audit.JournalAudit
open AssignedExecution AssignedCoverage AssignedDelta AssignedOrigin JournalIntervals ConfirmedCoverage
open Discharge
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P) (d : Duty String P)

def supported := listed a o && JournalRecords.check o.ledger.book (target a) a.cut a.knownThrough
  o.notice.id (entries o)

def fresh := disjoint (face a) (entries o) &&
  separate (face a) (entries o) (closed d.case a.cut a.cut)

def verdict : Option Bool := if supported a o then some (fresh a o d) else none

theorem read (answer : Bool) :
    verdict a o d = some answer ↔ supported a o = true ∧ fresh a o d = answer := by
  cases h : supported a o <;> simp [verdict,h]

theorem fresh_iff (c : Delay.Case String P) :
    fresh a o d = true ↔ (report a o d c).repeats = 0 ∧ (report a o d c).alreadyClosed = 0 := by
  rw [fresh,Bool.and_eq_true,noRepeats,separate_iff]
  rfl

variable (date : AssignedBar.delivered a) (valid : shared a o)
variable (snap : restored a d)

theorem decideBalance (answer : Bool) (check : verdict a o d = some answer)
    (n : Nat) (full : priceRead a o = .ok n) :
    (answer = true ↔ n = o.retained + o.holderRemaining) ∧
    (answer = false ↔ o.retained + o.holderRemaining < n) := by
  obtain ⟨c,hist,_⟩ := observed a o date valid n full
  obtain ⟨ok,rfl⟩ := (read a o d answer).mp check
  obtain ⟨listed,verified⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨sum,eq⟩ := AssignedOrigin.exact a o date valid d c snap hist listed verified n full
  have yes := (fresh_iff a o d c).trans eq.symm
  refine ⟨yes,?_⟩
  cases h : fresh a o d <;> simp [h] at yes ⊢ <;> omega

theorem decideParts (g : ClaimTransfer.GrantedPart)
    (someGrant : a.history.price.snapshot a.cut = .ok (some g,d))
    (inside : AssignedPortions.confined o g = true)
    (answer : Bool) (check : verdict a o d = some answer)
    (n pre buyer seller : Nat) (full : priceRead a o = .ok n)
    (early : AssignedSlices.slice a o 0 g.part.lo = .ok pre)
    (sold : AssignedSlices.slice a o g.part.lo g.part.hi = .ok buyer)
    (own : AssignedSlices.slice a o g.part.hi (face a) = .ok seller) :
    pre = 0 ∧ seller = o.retained ∧ (answer = true ↔ buyer = o.holderRemaining) ∧
      (answer = false ↔ o.holderRemaining < buyer) := by
  obtain ⟨c,hist,_⟩ := observed a o date valid n full
  obtain ⟨ok,rfl⟩ := (read a o d answer).mp check
  obtain ⟨listed,verified⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨zero,kept,sum,eq⟩ := AssignedPortions.reconcile a o date valid g d someGrant c hist
    listed inside verified n pre buyer seller full early sold own
  have yes := (fresh_iff a o d c).trans eq.symm
  refine ⟨zero,kept,yes,?_⟩
  cases h : fresh a o d <;> simp [h] at yes ⊢ <;> omega

theorem idle (empty : o.ledger.entries = []) : verdict a o d = some true := by
  have clear : o.ledger.book.records.filter (fun r => r.target == target a && !a.cut.before r.when) = [] := by
    refine Untouched.filtered _ _ ?_
    intro r m
    by_cases same : r.target = target a
    · obtain ⟨x,n,_⟩ := AssignedIsolation.priceRows a o date valid r m same
      rw [empty] at n
      contradiction
    simp [same]
  simp [verdict,supported,AssignedOrigin.listed,clear,JournalRecords.check,fresh,entries,
    JournalDelta.journal,empty,disjoint,separate]

theorem otherRecipient (wrong : a.history.notice.recipient ≠ o.holder) :
    verdict a o d = some true :=
  idle a o d date valid (other_recipient a o valid wrong).1

theorem barred (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true) :
    verdict a o d = some true :=
  idle a o d date valid (AssignedBar.barred a o date ((AssignedExecution.exact a o date).mp valid) expired)

end Obligations.Audit.JournalAudit
