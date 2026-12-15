import Audit.BookDischargeCutsShared
namespace Obligations.Audit.BookDischargeCuts
open Surety Surety.Change Surety.Lifecycle Surety.Deadline
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookWarning
open BookWarningCuts (ready choiceExact refundOK invariant)
variable (f : Facts K P) (loss : Impairment) (p : ConsecutivePayments K P)
  (day price demand : Nat) (n : PaymentNotice) (es : List BookWarning.Transfer)
local notation "B" => p.opening
local notation "A" => BookChronology.first p
local notation "Pay" => p.suretyPayment.day
local notation "Left" => price - p.debtorPayment.amount
local notation "Cash" => p.suretyPayment.amount

def revisedPosting : Option (PostedPayments K P) := do
  let prior ← amountAt f B p.demand loss Pay price
  let residual ← amountAt f A p.demand loss Pay Left
  return BookChronology.finish p (splitPayment Cash prior residual)

theorem postingExact (out : PostedPayments K P) :
    revisedPosting f loss p price = some out ↔
      ∃ x y, justified f B p.demand loss Pay price x ∧ justified f A p.demand loss Pay Left y ∧
        BookChronology.finish p (splitPayment Cash x y) = out := by
  simp only [← amountExact,revisedPosting]
  cases amountAt f B p.demand loss Pay price <;> cases amountAt f A p.demand loss Pay Left <;>
    simp [bind,Option.bind,pure]

def corrected (credit : Nat) :=
  partyOK f p day && partyOK f p Pay &&
  match revisedPosting f loss p price with
  | none => false
  | some out =>
    decide (out.creditedFromSurety = credit) && verify f loss p out day price demand &&
    refundOK p out n Pay es

def reconciles (credit : Nat) :=
  sameParty f p day ∧ sameParty f p Pay ∧
  ∃ out, revisedPosting f loss p price = some out ∧ out.creditedFromSurety = credit ∧
    trace f loss p out day price demand ∧ ready p out n Pay ∧
    ∃ r t, replay (initial Pay out.repeated r) es = some t ∧
      t.toDebtor ≤ t.toSurety ∧ t.toSurety ≤ out.repeated ∧ credit+t.toSurety ≤ Cash ∧
      ((∀ u, works Pay out.repeated es u → u = r) ↔ ∃ e ∈ es, 0 < e.cash)

theorem correctedExact (credit : Nat) :
    corrected f loss p day price demand n es credit = true ↔
    reconciles f loss p day price demand n es credit := by
  simp only [corrected,reconciles,Bool.and_eq_true,partyExact]
  cases eq : revisedPosting f loss p price with
  | none => simp
  | some out =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,refundOK,Bool.or_eq_true,choiceExact,Option.some.injEq]
    constructor
    · rintro ⟨⟨a,b⟩,⟨e,v⟩,d,u⟩
      have any : ∃ r, works Pay out.repeated es r :=
        u.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
      obtain ⟨r,t,run⟩ := any
      obtain ⟨l,h⟩ := invariant _ _ _ run (Nat.le_refl _) (Nat.zero_le _)
      refine ⟨a,b,out,rfl,e,(verifyExact _ _ _ _ _ _ _ d.2.1).mp v,d,r,t,run,l,h,?_,
        unique_choice _ _ _ _ ⟨t,run⟩⟩
      obtain ⟨x,y,_,_,rfl⟩ := (postingExact _ _ _ _ _).mp eq
      simp only [BookChronology.finish,splitPayment,initial] at h e
      omega
    rintro ⟨a,b,_,rfl,e,v,d,r,t,run,_⟩
    refine ⟨⟨a,b⟩,⟨e,(verifyExact _ _ _ _ _ _ _ d.2.1).mpr v⟩,d,?_⟩
    cases r
    · exact Or.inl ⟨t,run⟩
    · exact Or.inr ⟨t,run⟩

end Obligations.Audit.BookDischargeCuts
