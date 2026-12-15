import Audit.BookFillChargesAdd
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)

def aligned := min p.suretyPayment.amount b ≤ principal p ∧
  nextBase p q = dueBase (principal p - min p.suretyPayment.amount b)

def twelve (o : Full (fields Id Party V)) :=
  check p b other c terms xs q.reading o a out cut day amount ∧
  fits (tariffItem p q V) terms xs q.reading o ∧ fits (reviewItem p q V) terms xs q.reading o ∧
  fits (interestItem p q V) terms xs q.reading o

def extras (x : Option Nat) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k) :
    (k : Bool ⊕ Option X) → types Id Party V k
  | .inl flag => BookFine.sheet q x flag
  | .inr none => v
  | .inr (some k) => tail k

theorem same_iff (n : Nat) (t : (k : Bool ⊕ Option X) → types Id Party V k) :
    sameBase p q (fullRecord p b other c a n t) ↔ aligned p q b :=
  implied_iff p q _

theorem twelve_exact (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (o : Full (fields Id Party V)) :
    twelve p q terms xs b other c a out cut day amount o ↔
      aligned p q b ∧ supported q o ∧
      ∃ n, (lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)) ∧
        ∃ t : (k : Bool ⊕ Option X) → types Id Party V k, o = fullRecord p b other c a n t := by
  unfold twelve
  rw [check_exact _ _ _ _ _ _ _ _ _ _ _ _ _ ord,and_iff_right lastOK,← @and_assoc (fits (tariffItem p q V) terms xs q.reading o) _ _,charges_fit p q terms xs o ok,interest_fit]
  constructor
  · rintro ⟨⟨n,h,t,rfl⟩,⟨base,e,w⟩,_,v⟩
    exact ⟨(same_iff ..).mp base,⟨e,w,v⟩,n,h,t,rfl⟩
  rintro ⟨base,⟨e,w,v⟩,n,h,t,rfl⟩
  have g := (same_iff p q b other c a n t).mpr base
  exact ⟨⟨n,h,t,rfl⟩,⟨g,e,w⟩,g,v⟩

theorem all_choices (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (tail : (k : X) → V k) (n : Nat) (x : Option Nat) :
    (∃ v, twelve p q terms xs b other c a out cut day amount
      (fullRecord p b other c a n (extras q x v tail))) ↔
      aligned p q b ∧ (lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)) ∧
        BookSanctions.allowed q x := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨same,⟨_,w,_⟩,m,bounds,_,e⟩ := (twelve_exact _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK _).mp h
    have eq : n = m := Option.some.inj (congrFun e (.inl .surviving))
    exact ⟨same,eq.symm ▸ bounds,w⟩
  rintro ⟨same,h,w⟩
  obtain ⟨v,hv⟩ := DefaultInterestConsistency.interest_realizable _ ok.1
  exact ⟨v,(twelve_exact _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK _).mpr
    ⟨same,⟨rfl,w,hv⟩,n,h,extras q x v tail,rfl⟩⟩

end Obligations.Audit.BookFill
