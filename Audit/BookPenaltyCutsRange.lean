import Audit.BookAccessoryCutsComplete
import Audit.BookForfeitFinal
namespace Obligations.Audit.BookPenaltyCuts
open Penalty BookForfeit
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K]

structure Balance where
  paid : Nat
  left : Nat

def demand (loss : Nat) (b : Balance) :=
  if 0 < b.left ∧ loss < b.paid + b.left then b.paid + b.left else 0

def lower (loss : Nat) : List Balance → Nat
  | [] => 0
  | b :: bs => max (demand loss b) (lower loss bs)

def upper (hi : Nat) : List Balance → Nat
  | [] => hi
  | b :: bs => min (b.paid + b.left) (upper hi bs)

variable (loss : Nat) (bs : List Balance) (lo hi n : Nat)

def admissible (b : Balance) :=
  decide (loss ≤ b.paid + b.left ∧ (0 < b.left → b.paid + b.left ≤ max loss hi))

theorem row (b : Balance) (le : n ≤ hi) :
    max n loss - b.paid = b.left ↔
    admissible loss hi b = true ∧ demand loss b ≤ n ∧ n ≤ b.paid + b.left := by
  rw [admissible,decide_eq_true_eq,demand]
  split <;> omega

theorem bounds :
    (lo ≤ n ∧ n ≤ hi ∧ ∀ b ∈ bs, max n loss - b.paid = b.left) ↔
    bs.all (admissible loss hi) = true ∧ max lo (lower loss bs) ≤ n ∧ n ≤ upper hi bs := by
  induction bs with
  | nil => simp [lower,upper]
  | cons b bs ih =>
    simp only [List.forall_mem_cons,List.all_cons,Bool.and_eq_true,lower,upper]
    constructor
    · rintro ⟨l,h,e,u⟩
      obtain ⟨v,w,z⟩ := (row loss hi n b h).mp e
      obtain ⟨a,c,d⟩ := ih.mp ⟨l,h,u⟩
      exact ⟨⟨v,a⟩,by omega⟩
    rintro ⟨⟨v,a⟩,c,d⟩
    obtain ⟨l,h,u⟩ := ih.mpr ⟨a,by omega⟩
    exact ⟨l,h,(row loss hi n b h).mpr ⟨v,by omega⟩,u⟩

structure Hearing where
  due : Nat
  contribution : Option Contribution404
  after : Nat
  grounds : Grounds
  minimum : Nat
  unit : MinimumUnitReading
  loss : Nat
  reports : List Balance

variable (o : Origin) (h : Hearing)

def rev := (ordinary h.grounds).review o
def bottom := max (low h.after h.minimum (rev o h)) (lower h.loss h.reports)
def top := upper (high h.after h.minimum (rev o h)) h.reports

def valid :=
  (match h.contribution with
    | none => decide (h.after = h.due)
    | some x => x.established && decide (x.remainingByCourt ≤ h.due ∧ h.after = x.remainingByCourt)) &&
  decide (¬ ((h.after ≠ 0 ∧ rev o h = .classifyIncrease) ∨
    (rev o h = .mayReduce ∧ h.after = 1 ∧ h.minimum = 0 ∧ h.unit = .bookGap))) &&
  h.reports.all (admissible h.loss (high h.after h.minimum (rev o h)))

def explains (award : Nat) :=
  residual ⟨o,h.due⟩ h.contribution h.after ∧
  decideAmount ⟨o,h.due⟩ h.contribution (ordinary h.grounds) (some award) h.minimum h.unit =
    .ok ⟨h.due,h.after,award⟩ ∧
  ∀ b ∈ h.reports,
    let c := (Decision.mk h.due h.after award).compensation .offset h.loss
    c.penalty + c.damages - b.paid = b.left

theorem validExact : valid o h = true ↔
    residual ⟨o,h.due⟩ h.contribution h.after ∧ ¬ blocked h.after h.minimum (rev o h) h.unit ∧
    h.reports.all (admissible h.loss (high h.after h.minimum (rev o h))) = true := by
  cases e : h.contribution <;> simp only [valid,e,residual,blocked,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem explainsExact (award : Nat) :
    explains o h award ↔ valid o h = true ∧ bottom o h ≤ award ∧ award ≤ top o h := by
  rw [explains,validExact]
  simp only [(offset_loss h.due h.after award h.loss).1]
  constructor
  · rintro ⟨r,u,w⟩
    have p := (amount_iff _ _ _ r _ _ _ award).mp u
    obtain ⟨b,c,d⟩ := (endpoints ..).mp p
    obtain ⟨a,l,k⟩ := (bounds h.loss h.reports _ _ award).mp ⟨c,d,w⟩
    exact ⟨⟨r,b,a⟩,l,k⟩
  rintro ⟨⟨r,b,a⟩,l,k⟩
  obtain ⟨c,d,w⟩ := (bounds h.loss h.reports _ _ award).mpr ⟨a,l,k⟩
  exact ⟨r,(amount_iff _ _ _ r _ _ _ award).mpr ((endpoints ..).mpr ⟨b,c,d⟩),w⟩

end Obligations.Audit.BookPenaltyCuts
