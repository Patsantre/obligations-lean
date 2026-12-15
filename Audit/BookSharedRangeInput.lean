import Audit.BookSharedHistoryAmounts
import Audit.BookRawTests
namespace Obligations.Audit.BookSharedRange
open BookBeneficiary BookVariable
open BookSharedHistory (pool)
set_option maxHeartbeats 1500000

def ordered (d : Data) (xs : List Point) :=
  ∃ p, scan start xs = some p ∧ p.reimbursed ≤ d.received

def history (d : Data) (ls : List (List Point)) (b : Nat) :=
  (∀ xs ∈ ls, ordered d xs) ∧ d.received ≤ d.paid ∧
  (∀ n, d.fixed = some n → b = n) ∧
  ∃ f, consistent d.paid d.loss (pool ls) f ∧ f d.received = b

def clock (d : Data) (xs : List Point) :=
  (scan start xs).any fun p => decide (p.reimbursed ≤ d.received)

theorem dated (d : Data) (xs : List Point) : clock d xs = true ↔ ordered d xs := by
  cases h : scan start xs <;> simp [clock,h,ordered,Option.any]

theorem limit (d : Data) (ls : List (List Point)) (ok : ∀ xs ∈ ls, ordered d xs)
    (x : Point) (m : x ∈ pool ls) : x.reimbursed ≤ d.received := by
  obtain ⟨xs,a,h⟩ := (Consistency.Composition.member_bind id ls x).mp m
  obtain ⟨p,s,t⟩ := ok xs a
  exact Nat.le_trans ((chain _ _ _ s).2.1 x (.tail _ h)).2.1 t

def restrictRange (fix : Option Nat) (i : Nat × Nat) :=
  let l := max i.1 (fix.getD 0)
  let u := min i.2 (fix.getD i.2)
  if l ≤ u then some (l,u) else none

def contains (i : Option (Nat × Nat)) (b : Nat) :=
  ∃ t, i = some t ∧ t.1 ≤ b ∧ b ≤ t.2

theorem restrict_iff (fix : Option Nat) (i : Nat × Nat) (b : Nat) :
    contains (restrictRange fix i) b ↔ i.1 ≤ b ∧ b ≤ i.2 ∧
    ∀ n, fix = some n → b = n := by
  unfold restrictRange
  dsimp only
  split <;> cases fix <;> simp_all [contains] <;> omega

def allowedRange (d : Data) (ls : List (List Point)) :=
  if ls.all (clock d) then
    (rangeAt d.paid d.loss (pool ls) d.received).bind (restrictRange d.fixed)
  else none

theorem exact (d : Data) (ls : List (List Point)) (b : Nat) :
    contains (allowedRange d ls) b ↔ history d ls b := by
  have check : ls.all (clock d) = true ↔ ∀ xs ∈ ls, ordered d xs := by
    simp [List.all_eq_true,dated]
  have span := range_iff d.paid d.loss (pool ls) d.received b
  unfold allowedRange history
  split
  · rename_i h
    have ok := check.mp h
    cases t : rangeAt d.paid d.loss (pool ls) d.received with
    | none =>
      simp [t] at span
      simp [contains]
      exact fun _ u _ good => span u (fun x m => Nat.le_trans (limit _ _ ok x m) u) good
    | some i =>
      simp [t] at span
      change contains (restrictRange d.fixed i) b ↔ _
      rw [restrict_iff,← and_assoc,span]
      exact ⟨fun h => ⟨ok,h.1.1,h.2,h.1.2.2⟩,fun h =>
        ⟨⟨h.2.1,fun x m => Nat.le_trans (limit _ _ ok x m) h.2.1,h.2.2.2⟩,h.2.2.1⟩⟩
  rename_i h
  simp [contains,mt check.mpr h]

end Obligations.Audit.BookSharedRange
