import Audit.BookYieldRegisterBase
namespace Obligations.Audit.BookYieldRegister
open InterestForUse UseInterestConsistency PaymentComponents Consistency Composition
open CurrencyClause (Nominal Rounding Medium)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
open BookFXRegister (Quote)

abbrev Row := Option (Medium × Bool × Posting)

def evaluate (v : Version) (later : Bool) (d : Nat) : Option Quote → Row
  | some (.pay m n _) => some (m,raised v later d,post v later n d)
  | _ => none

def obeys (v : Version) (later : Bool) (d : Nat) (q : Option Quote) (y : Row) : Prop :=
  match q with
  | some (.pay m n _) =>
    ∃ b p, y = some (m,b,p) ∧
      (b = true ↔ active v later d ∧ ∃ k, v.cap.base (debt v n) = .ok k ∧ n < k) ∧
      Witness period (hearing v later n d) (balances v n p)
  | _ => y = none

theorem obeysExact (v : Version) (later : Bool) (d : Nat) (q : Option Quote) (y : Row) :
    obeys v later d q y ↔ y = evaluate v later d q := by
  cases q with
  | none => rfl
  | some p =>
    cases p <;> try rfl
    rename_i m n pos
    simp only [obeys,evaluate,postExact,← raisedExact]
    constructor
    · rintro ⟨b,z,rfl,h,rfl⟩
      rw [Bool.eq_iff_iff.mpr h]
    rintro rfl
    exact ⟨_,_,rfl,Iff.rfl,rfl⟩

def facts (v : Version) : BookYield.Facts :=
  ⟨v.both,v.excluded,(v.calendar 1).refinancingBps,(v.calendar 1).specificBps⟩

def reference (v : Version) :=
  let f := facts v
  f.both && !f.excluded && (f.specific.orElse fun _ => f.refinancing).elim false
    (fun k => decide (33893 ≤ k ∧ k ≤ 35630))

def matchesExample (v : Version) :=
  Witness period (BookYield.assess (facts v)) (.ok (BookUse.result BookWireTests.w BookUseTests.row))

theorem referenceExact (v : Version) :
    reference v = true ↔ matchesExample v := by
  rw [matchesExample,BookYield.original_iff,BookYield.limits]
  unfold reference
  cases e : (facts v).specific.orElse (fun _ => (facts v).refinancing) <;>
    simp [e,Option.elim,and_assoc]

abbrev Case := BookFXRegister.Case × Version

def profile (newer : Bool) : CurrencyConsistency.Reading :=
  if newer then .plenum54 else .sarbash

def days (x : Case) (newer : Bool) : List Nat :=
  match BookFXRegister.route x.1.2 (profile newer) with
  | some none => BookFXRegister.dates x.1.2.window
  | some (some (some d)) => [d]
  | _ => []

def price (x : Case) (newer : Bool) (d : Nat) :=
  if d ∈ days x newer then some (BookFXRegister.quote (profile newer) x.1.2.terms d) else none

def explained (x : Case) (newer : Bool) (d : Nat) (q : Option Quote) : Prop :=
  if d ∈ days x newer then
    ∃ a, q = some a ∧ BookFXRegister.answer (profile newer) x.1.2.terms d = BookFXRegister.claim a
  else q = none

theorem explainedExact (x : Case) (newer : Bool) (d : Nat) (q : Option Quote) :
    explained x newer d q ↔ q = price x newer d := by
  unfold explained price
  split <;> simp [BookFXRegister.quoteExact]

abbrev Entries := Bool → Bool → Nat → Row
def result (x : Case) : Entries := fun newer later d =>
  evaluate x.2 later d (price x newer d)

def writes (x : Case) (y : Entries) :=
  ∀ newer d, ∃ q, explained x newer d q ∧
    ∀ later, obeys x.2 later d q (y newer later d)

theorem writesExact (x : Case) (y : Entries) : writes x y ↔ y = result x := by
  simp only [writes,explainedExact,obeysExact]
  constructor
  · intro h
    funext newer later d
    obtain ⟨_,rfl,f⟩ := h newer d
    exact f later
  rintro rfl a d
  exact ⟨_,rfl,fun _ => rfl⟩

end Obligations.Audit.BookYieldRegister
