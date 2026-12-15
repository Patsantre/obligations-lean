import Audit.BookWarningElection
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

def twice (p : Security.Position String String) : ConsecutivePayments String String :=
  let f := BookSubrogation.file p ⟨0,[],1,0,0,0,0,0,0⟩
  ⟨{f with journal := []},⟨2,p.due⟩,⟨3,p.due⟩,Nat.le_succ 2,{},.unsecuredFirst⟩

def absent : PaymentNotice := {suretyKnownToDebtor := true}

theorem posted_twice :
    (twice BookAccessory.base).post =
      .ok (BookChronology.finish (twice BookAccessory.base) ⟨0,290,290⟩) := by rfl

def explains (es : List Transfer) :=
  ∃ r a b, (twice (y .backing).1.principal).elect absent 3 r = .ok a ∧ ledger a es = some b

def possible (es : List Transfer) :=
  (replay (initial 3 290 .refundFromCreditor) es).isSome ||
  (replay (initial 3 290 .recourseAgainstDebtor) es).isSome

theorem report_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (es : List Transfer) : explains y es ↔ possible es = true := by
  obtain ⟨i,u,v,b,d,_,_⟩ := price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h
  have a : (y .backing).1.principal.basis = .contract := (h .backing).1.2.2.2.2.2.1.1
  have eq : (y .backing).1.principal = BookAccessory.base := by
    generalize (y .backing).1.principal = p at i u v b d a ⊢
    cases p
    simp only [BookAccessory.base,Security.Position.mk.injEq]
    exact ⟨i,u,v,a,b,d⟩
  unfold explains
  rw [eq]
  have ok (r : Surety.Remedy) := ledger_iff _ absent 3 r _ posted_twice
    (by decide) (by decide) (by rfl) es
  simp only [ok,works,possible,Bool.or_eq_true]
  change (∃ r t, replay (initial 3 290 r) es = some t) ↔ _
  constructor
  · rintro ⟨r,t,e⟩
    cases r <;> simp [e]
  rintro (e|e)
  · exact ⟨.refundFromCreditor,_,Option.some_get e |>.symm⟩
  · exact ⟨.recourseAgainstDebtor,_,Option.some_get e |>.symm⟩

end Obligations.Audit.BookWarning
