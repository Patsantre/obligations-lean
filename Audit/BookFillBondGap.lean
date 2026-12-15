import Audit.BookFillBondProgram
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
variable (s : Supply Id Party (saleFields Id Party V) afterSale)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing out pool cash s)))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

variable (tail : (k : X) → V k)

theorem twentyOne_gap (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (sequence : p.suretyPayment.day ≤ cut.day) (ended : cut.day ≤ day)
    (balance : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (poolOK : bookBalance p out = .ok pool)
    (allowed : BookSanctions.allowed q x) :
    let possible := fun n => ∃ z, twentyOne p q terms xs b other c a out cut day amount
      x comparison u f closed hearing pool cash tail n (payout terms pool cash q.reading) z
    (∃ n, possible n) ∧
    ((∃ issue, BookChronology.claims p out cut day xs = .error issue) ↔
      ∃ n m, possible n ∧ possible m ∧ n ≠ m) := by
  intro poss
  have good := last p out a b run before after
  have compatible := linked p q b a out run before after cap link
  let t := summaryOf out cut day xs
  have exactResult (n : Nat) : poss n ↔ lo amount t ≤ n ∧ n ≤ hi amount t := by
    dsimp only [poss]
    rw [bond_projection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail ok ord good fault,
      all_choices _ _ _ _ _ _ _ _ _ _ _ _ ok ord good,and_iff_right bondOK,and_iff_right poolOK,
      and_iff_right rfl,and_iff_right same,and_iff_right compatible,and_iff_left allowed]
  have limits := endpoints cut day amount t (summary_ok out cut day xs).2
  have lower := (exactResult _).mpr ((range ..).mp limits.1)
  have upper := (exactResult _).mpr ((range ..).mp limits.2)
  refine ⟨⟨_,lower⟩,?_⟩
  have gaps := ((BookChronology.program p out a b cut day amount q.reading run before after ord
    sequence ended balance).2 xs).2.2.2
  rw [gaps,docket,uncertain]
  constructor
  · intro h
    exact ⟨_,_,lower,upper,Nat.ne_of_lt h⟩
  rintro ⟨n,m,h,g,ne⟩
  have hn := (exactResult n).mp h
  have hm := (exactResult m).mp g
  change lo amount t < hi amount t
  omega

end Obligations.Audit.BookFill
