import Audit.BookFillReceiptScope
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
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (hearing : Surety.Hearing Id Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (tail : (k : X) → V k)

def afterReceipt (n : Nat) :=
  ∃ z, twentyOne p q terms xs b other c a B cut day amount x comparison u f closed hearing
    pool cash tail n (some d) z

local notation "P" => afterReceipt p q terms xs b other c a out cut day amount x comparison u f closed hearing pool cash onDay d tail
local notation "T" => summaryOf B cut day xs

theorem receipt_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (allowed : BookSanctions.allowed q x) (n : Nat) :
    P n ↔ lo amount T ≤ n ∧ n ≤ hi amount T := by
  obtain ⟨poolOK,_,_,e⟩ := realized_balances p q terms out cut day amount pool cash onDay d run link sale
  have good : matchesLast p B b := last p out a b run before after
  have base := linked p q b a out run before after cap link
  unfold afterReceipt
  rw [bond_projection p q terms xs b other c a B cut day amount x comparison u f closed hearing
    pool cash tail ok ord good fault,all_choices _ _ _ _ _ _ _ _ _ _ _ _ ok ord good,
    and_iff_right bondOK,and_iff_right poolOK,and_iff_right e.symm,and_iff_right same,
    and_iff_right base,and_iff_left allowed]

theorem receipt_program (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (allowed : BookSanctions.allowed q x) :
    (∃ n, P n) ∧
    (∀ v, BookChronology.claims p B cut day xs = .ok v ↔
      ∃ n, v = result (B).file n ∧ ∀ m, P m ↔ m = n) ∧
    ((∃ issue, BookChronology.claims p B cut day xs = .error issue) ↔
      ∃ n m, P n ∧ P m ∧ n ≠ m) := by
  have exactResult := receipt_exact p q terms xs b other c a out cut day amount x comparison
    u f closed hearing pool cash onDay d tail ok run before after ord cap link fault same bondOK sale allowed
  have scanned := summary_ok B cut day xs
  have e := decision_exact (B).file cut day xs amount p.demand p.imputation
    (BookChronology.posted p out run).1 sale.ended sale.dueNow T scanned.1
  have limits := endpoints cut day amount T scanned.2
  have lower := (exactResult _).mpr ((range ..).mp limits.1)
  have upper := (exactResult _).mpr ((range ..).mp limits.2)
  unfold BookChronology.claims
  rw [e]
  refine ⟨⟨_,lower⟩,?_,?_⟩
  · intro v
    constructor
    · intro h
      unfold decision at h
      split at h
      · rename_i eq
        cases h
        refine ⟨_,rfl,fun m => ?_⟩
        rw [exactResult,eq]
        omega
      split at h <;> contradiction
    rintro ⟨n,rfl,unique⟩
    have l := (unique _).mp lower
    have h := (unique _).mp upper
    simp [decision,l,h]
  rw [error_exact _ cut day _ _ scanned.2,uncertain]
  constructor
  · intro h
    exact ⟨_,_,lower,upper,Nat.ne_of_lt h⟩
  rintro ⟨n,m,h,g,ne⟩
  have hn := (exactResult n).mp h
  have hm := (exactResult m).mp g
  omega

end Obligations.Audit.BookFill
