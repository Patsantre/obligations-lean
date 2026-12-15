import Audit.BookOrderMixedInterHolderScope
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
structure Claim (P : Type) where
  part : Subsidiary.Portion
  roles : Roles P
  amount : Nat

variable (f : Path.File P) (cut seen : Moment) (q : Claim P)
def holds (a : Path.Layout P) :=
  ∀ i, inside q.part i → (a i).current = q.roles

def throughUnit (a : Path.Layout P) : Nat → Bool
  | 0 => true
  | i+1 => throughUnit a i && decide (q.part.lo ≤ i → (a i).current = q.roles)

theorem through_exact (a : Path.Layout P) (n : Nat) :
    throughUnit q a n = true ↔ ∀ i, q.part.lo ≤ i ∧ i < n → (a i).current = q.roles := by
  induction n with
  | zero => simp [throughUnit,Nat.not_lt_zero]
  | succ n ih =>
    rw [throughUnit,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨h,k⟩ i ⟨l,u⟩
      by_cases e : i = n
      · subst i; exact k l
      exact h i ⟨l,by omega⟩
    exact fun h => ⟨fun i x => h i ⟨x.1,Nat.lt_succ_of_lt x.2⟩,fun x => h n ⟨x,Nat.lt_succ_self _⟩⟩

def checkUnits (a : Path.Layout P) := throughUnit q a q.part.hi
theorem units_exact (a : Path.Layout P) : checkUnits q a = true ↔ holds q a :=
  through_exact q a _

def title := ∃ a, Path.possible cut seen f a ∧ holds q a

def readTitle : Bool :=
  match Path.run cut seen (Path.chronological f) with
  | .error _ => false
  | .ok a => checkUnits q a

theorem readTitle_exact : readTitle f cut seen q = true ↔ title f cut seen q := by
  cases h : Path.run cut seen (Path.chronological f) <;>
    simp [readTitle,title,← Path.recover,h,units_exact]

theorem sameUnit (p : Claim P) (h : title f cut seen q) (k : title f cut seen p)
    (i : Nat) (m : inside q.part i) (n : inside p.part i) : q.roles = p.roles := by
  obtain ⟨a,u,v⟩ := h
  obtain ⟨b,w,z⟩ := k
  cases Path.uniqueLayout _ _ _ a b u w
  exact (v i m).symm.trans (z i n)

theorem change (later : Moment) (le : later.before cut = false) (p : Claim P)
    (h : title f cut seen q) (k : title f later seen p)
    (i : Nat) (m : inside q.part i) (n : inside p.part i) (ne : q.roles ≠ p.roles) :
    ∃ d ∈ f.deeds, cut.before (Path.date d) = true ∧ later.before (Path.date d) = false ∧
      inside (Path.scope d) i := by
  obtain ⟨a,u,v⟩ := h
  obtain ⟨b,w,z⟩ := k
  apply Path.requiresDeed cut later seen f le a b u w i
  intro eq
  exact ne ((v i m).symm.trans (eq ▸ z i n))

variable (out : Setoff.Result P)
def rest := out.remaining f.source.target cut (.part q.part)
def validClaim :=
  (0 < q.amount ∧ q.part.lo < q.part.hi ∧ q.part.hi ≤ f.source.face) ∧
  rest f cut q out = .ok q.amount ∧ title f cut seen q

def validate : Bool :=
  decide (0 < q.amount ∧ q.part.lo < q.part.hi ∧ q.part.hi ≤ f.source.face) &&
  match rest f cut q out with
  | .error _ => false
  | .ok n => decide (n = q.amount) && readTitle f cut seen q

theorem validate_exact : validate f cut seen q out = true ↔ validClaim f cut seen q out := by
  cases h : rest f cut q out <;> simp [validate,validClaim,h,readTitle_exact]
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
