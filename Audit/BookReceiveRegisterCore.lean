import Audit.BookReceiptTests
namespace Obligations.Audit.BookReceiveRegister
open ProperRecipient RecipientPayment RecipientConsistency BookReceipt
open Consistency Composition BookFill.ChargeTests
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Version where
  route : Route
  papers : Presentation
  request : Option Nat
  ready : Bool

def tender (v : Version) : Tender (BookRevaluation.frame BookWireTests.sales counter.before) :=
  {BookCash.target counter.cash counter.before with proof := v.papers}

def context (v : Version) : Context (tender v) :=
  ⟨(original (fileAt counter)).opening,v.request,v.ready⟩

structure Entry where
  waited : Bool
  notarial : Bool
  shown : Nat
  liberal : Nat
  common : Option Nat
  deriving DecidableEq

def entry (v : Version) (d : Nat) : Entry :=
  ⟨decide (d < v.route.cash.day) && v.papers.waitExcused d v.request v.ready,
   v.papers.mayAskForNotarialProofUnder312_2 d,
   credit v.route d (tender v),credit (broad v.route) d (tender v),
   BookReceipt.report v.route d (tender v)⟩

def permits (p : Presentation) (d : Nat) :=
  p.basis = .simplePaperFromAgent ∧ p.procedure = .statutory ∧
  byDay p.confirmedByCreditorOn d = false ∧ byDay p.notarizedPowerShownOn d = false

def completed (r : Route) (d : Nat) :=
  r.authority.bindsCreditor = true ∨
    (total r.receipts = r.cash.amount ∧ ∀ x ∈ r.receipts, 0 < x.amount → x.day ≤ d)

def explains (v : Version) (d : Nat) (e : Entry) :=
  (∃ x y, Witness recipient (view (context v) v.route d) x ∧
    Witness recipient (view (context v) (broad v.route) d) y ∧
    x.waiting = e.waited ∧ x.credited = e.shown ∧ y.credited = e.liberal) ∧
  (e.notarial = true ↔ permits v.papers d) ∧
  e.common = (if e.liberal = e.shown then some e.shown else none) ∧
  (v.route.cash.day ≤ d → (e.common = some v.route.cash.amount ↔ completed v.route d))

theorem full (v : Version) (d : Nat) (paid : v.route.cash.day ≤ d) :
    (entry v d).common = some v.route.cash.amount ↔ completed v.route d := by
  have other : (tender v).recipient ≠ (BookRevaluation.frame BookWireTests.sales counter.before).seller :=
    by change "получатель" ≠ "К"; decide
  exact (actual_receipt v.route d (tender v) paid).trans
    (or_congr (or_iff_right other) Iff.rfl)

theorem explainsExact (v : Version) (d : Nat) (e : Entry) :
    explains v d e ↔ e = entry v d := by
  constructor
  · rintro ⟨⟨x,y,h,k,u,i,j⟩,ask,b,_⟩
    rw [read_day] at h k
    subst x y
    have a : e.notarial = v.papers.mayAskForNotarialProofUnder312_2 d := by
      have eq := ask.trans (special v.papers d).symm
      exact Bool.eq_iff_iff.mpr eq
    cases e
    simp only at u i j a b
    rw [b,← u,← i,← j,a]
    rfl
  rintro rfl
  exact ⟨⟨_,_,(read_day ..).mpr rfl,(read_day ..).mpr rfl,rfl,rfl,rfl⟩,
    special _ _,rfl,full v d⟩

end Obligations.Audit.BookReceiveRegister
