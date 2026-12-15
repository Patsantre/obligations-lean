import Audit.BookSiteBalance
namespace Obligations.Audit.BookSite
open Consistency Composition

open BankPayment WireConsistency WireBook PaymentAllocation PaymentComponents DesignatedPayment
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq B]

variable (b : Book s B L) (day : Nat) (i : Side)
def later := {b with reading := Reading.plenum54}

def personal (day : Nat) (x : Entry K B L) :=
  x.wire.creditedToCreditorAccount.any fun n => decide (n ≤ day)

theorem later_amount (x : Entry K B L) :
    amount b day i (personal day) x = contribution (later b) day x i := by
  by_cases side : x.side = i
  · cases h : b.reading <;> by_cases banks : x.wire.payerBank = x.wire.creditorBank <;>
      cases date : x.wire.creditedToCreditorAccount <;>
        simp [amount,contribution,later,legalDay,Wire.performanceDay,h,banks,side,personal,date,Option.any]
  simp [amount,contribution,side]

theorem later_sum (xs : List (Entry K B L)) :
    sum b day i (personal day) xs = paid (later b) day i xs := by
  induction xs <;> simp_all [sum,paid,later_amount]

theorem consistent_later [DecidableEq K] (book : Nat → Accounts s)
    (ok : Ledger (later b) book) (d : Debt) (fixed : safeBalance b day i = some d) :
    (book day).debt i = d := by
  have eq := (safe_iff ..).mp fixed (personal day)
  unfold after at eq
  rw [later_sum] at eq
  rw [exact_balance _ _ _ ok]
  exact eq

theorem once_fixed (n : Nat) (le : day ≤ n) (d : Debt) (fixed : safeBalance b day i = some d) :
    ∃ z, safeBalance b n i = some z := by
  have e := (safe_iff ..).mp fixed
  have init := e (fun _ => false)
  unfold after at init
  rw [base] at init
  change closing b day i = d at init
  subst d
  refine ⟨closing b n i,(safe_iff ..).mpr ((stable ..).mpr ?_)⟩
  rcases (stable ..).mp e with clear|sat
  · exact Or.inl clear
  exact Or.inr (Nat.le_trans sat (monotone b day i b.rows n le))

end Obligations.Audit.BookSite
