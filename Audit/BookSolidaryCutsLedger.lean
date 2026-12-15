import Audit.BookSharedMatrixComplete
import Audit.BookDefenceTests
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookDemand BookDefence Consistency Composition
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k : Nat}

structure Flags where
  valid : Bool := true
  expired : Bool := false
  pleaded : Bool := false
  deriving DecidableEq

def Flags.facts (b : Flags) : SeveralDebtors.ClaimFacts :=
  ⟨b.valid,b.expired,b.pleaded⟩

def Flags.apply (b : Flags) : SeveralDebtors.PersonalEvent → Flags
  | .periodExpires => {b with expired := true}
  | .limitationPleaded => {b with pleaded := true}
  | .invalidityEstablished => {b with valid := false}

inductive Action (n : Nat) where
  | money (e : ExternalEvent n)
  | personal (i : Fin n) (e : SeveralDebtors.PersonalEvent)
  | periodOpen (i : Fin n)
  | common (blocks : Bool)

structure Start (n : Nat) where
  multiple : 2 ≤ n
  initial : Fin n → Flags
  blocked : Bool

def update (b : Start n) : Action n → Start n
  | .money _ => b
  | .common v => {b with blocked := v}
  | .personal i e => {b with initial := fun j => if j = i then (b.initial j).apply e else b.initial j}
  | .periodOpen i => {b with initial := fun j =>
      if j = i then {b.initial j with expired := false} else b.initial j}

def events : List (Action n) → List (ExternalEvent n)
  | [] => []
  | .money e :: xs => e :: events xs
  | _ :: xs => events xs

def allPositive : List (ExternalEvent n) → Bool
  | [] => true
  | .demand _ q :: xs => decide (0 < q) && allPositive xs
  | _ :: xs => allPositive xs

theorem positiveExact (es : List (ExternalEvent n)) :
    allPositive es = true ↔ positive es := by
  induction es with
  | nil => simp [allPositive,positive]
  | cons e es ih => cases e <;> simp [allPositive,positive,ih]

def opening (n face : Nat) : Ledger n face := Account.start .solidaryDebtors
def admits (face : Nat) (xs : List (Action n)) :=
  allPositive (events xs) && decide (need (events xs) ≤ face)

theorem admitsExact (face : Nat) (xs : List (Action n)) :
    admits face xs = true ↔ valid (opening n face) (events xs) := by
  rw [admits,Bool.and_eq_true,positiveExact,decide_eq_true_eq,exact_threshold]
  rfl

theorem validPart (face : Nat) (xs : List (Action n)) (ok : admits face xs = true) (d : Nat) :
    valid (opening n face) (events (xs.take d)) := by
  have part (ys : List (Action n)) (a : Ledger n face) (h : valid a (events ys)) (t : Nat) :
      valid a (events (ys.take t)) := by
    induction ys generalizing a t with
    | nil => simp [events,valid]
    | cons z ys ih =>
      cases t with
      | zero => simp [events,valid]
      | succ u =>
        cases z <;> simp only [List.take,events,valid] at h ⊢
        · exact ⟨h.1,ih _ h.2 u⟩
        all_goals exact ih a h u
  exact part _ _ ((admitsExact ..).mp ok) d

theorem groupExact (face : Nat) (xs : List (Action n)) (ok : admits face xs = true)
    (d : Nat) (j : Fin n) (others : List (Fin n)) (q : Nat) :
    valid (opening n face) (events (xs.take d) ++ sendTo (j :: others) q) ↔
    0 < q ∧ q ≤ face - cash (events (xs.take d)) := by
  rw [after_group,and_iff_right (validPart face xs ok d)]
  rfl

end Obligations.Audit.BookSolidaryCuts
