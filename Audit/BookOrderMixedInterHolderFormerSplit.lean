import Audit.BookOrderMixedInterHolderFormerNotice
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
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
variable (s : Sale P)
inductive Split (r : Relation) : Queue P → Queue P → Queue P → Prop
  | nil : Split r [] [] []
  | keep {p xs paid wrong} (ok : result s p r = some true) (next : Split r xs paid wrong) :
    Split r (p :: xs) (p :: paid) wrong
  | reject {p xs paid wrong} (bad : result s p r = some false) (next : Split r xs paid wrong) :
    Split r (p :: xs) paid (p :: wrong)

def divide : Queue P → (Queue P → Queue P → Constraint) → Constraint
  | [],k => k [] []
  | p :: xs,k => classify s p fun ok =>
    divide xs fun paid wrong => if ok then k (p :: paid) wrong else k paid (p :: wrong)

theorem divide_exact {r : Relation} (hr : chronological r) (xs : Queue P)
    (k : Queue P → Queue P → Constraint) : (divide s xs k).run r = true ↔
      ∃ paid wrong, Split s r xs paid wrong ∧ (k paid wrong).run r = true := by
  induction xs generalizing k with
  | nil =>
    constructor
    · exact fun h => ⟨[],[],.nil,h⟩
    rintro ⟨_,_,a,b⟩
    cases a; exact b
  | cons p xs ih =>
    rw [divide,classify_exact _ _ hr]
    simp only [ih]
    constructor
    · rintro ⟨(_|_),h,a,b,m,n⟩
      · exact ⟨_,_,.reject h m,n⟩
      exact ⟨_,_,.keep h m,n⟩
    rintro ⟨_,_,m,n⟩
    cases m with
    | keep h a => exact ⟨true,h,_,_,a,n⟩
    | reject h a => exact ⟨false,h,_,_,a,n⟩

variable {s : Sale P} {r : Relation} {xs paid wrong : Queue P}

theorem unique (h : Split s r xs paid wrong) {ys zs : Queue P} (g : Split s r xs ys zs) :
    paid = ys ∧ wrong = zs := by
  induction h generalizing ys zs with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | keep a _ ih =>
    cases g with
    | keep _ m => obtain ⟨rfl,rfl⟩ := ih m; exact ⟨rfl,rfl⟩
    | reject b _ => simp [a] at b
  | reject a _ ih =>
    cases g with
    | reject _ m => obtain ⟨rfl,rfl⟩ := ih m; exact ⟨rfl,rfl⟩
    | keep b _ => simp [a] at b

theorem partitioned (h : Split s r xs paid wrong) (p : Ticket P) :
    (p ∈ paid ↔ p ∈ xs ∧ result s p r = some true) ∧
    (p ∈ wrong ↔ p ∈ xs ∧ result s p r = some false) ∧
    (p ∈ xs → result s p r ≠ none) := by
  induction h with
  | nil => simp
  | @keep y ys a b ok _ ih | @reject y ys a b ok _ ih =>
    by_cases e : p = y
    · subst y; simp [ok,ih.1,ih.2.1]
    simp [e,ih]
    exact ih.2.2

open BatchPayments (sum)
theorem counts (h : Split s r xs paid wrong) (f : Ticket P → Nat) :
    sum f xs = sum f paid + sum f wrong := by
  induction h with
  | nil => rfl
  | keep _ _ ih | reject _ _ ih => simp only [sum]; omega

def amount (p : Ticket P) := p.payment.payment.cash

theorem conserved {ns : Notices P} {seen : Moment} {b : Ledger P}
    {ls : Lines P} {out : Setoff.Result P} (h : Split s r xs paid wrong)
    (route : Route ns seen b r [] paid ls out) :
    sum (fun z => z.2.1.total) ls + sum (fun z => z.2.2 .unapplied) ls +
      sum amount wrong = sum amount xs := by
  rw [cash route,counts h amount]
  rfl
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
