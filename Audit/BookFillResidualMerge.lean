import Audit.BookFillResidualRows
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
variable (m : Resale Id Party)
variable (g : DealFacts Id Party) (acct : Collection Id Party d)
variable (s : Supply Id Party (titleFields Id Party V) afterTitle)
local notation "S" => withTitle p d m onDay cut g acct s
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D

abbrev Columns (X : Type) := Key ⊕ Option (Bool ⊕ Option (Option (Option (Option (SuccessorKey ⊕ (TitleKey ⊕ X))))))
def freeColumn (i : X) : Columns X :=
  .inr (some (.inr (some (some (some (some (.inr (.inr i))))))))

variable (n : Nat) (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
noncomputable def compose32 (tail : (k : X) → V k) : Full (titleFields Id Party V) :=
  fullRecord p b other c a n (extras q x v
    (output z (episodeTail q (saleTail (some d)
      (extendIV p b cut d m (titleTail p d m onDay cut g acct tail))))))

local notation "C" => compose32 p q b other c a cut x onDay d m g acct n z v (V := V)

theorem frozen32 (t w : (k : X) → V k) (k : Columns X) (fixed : ¬ ∃ i, freeColumn i = k) :
    C t k = C w k := by
  rcases k with (i | (_ | (l | (_ | (_ | (_ | (_ | (j | (k | y)))))))))
  all_goals first | rfl | exact False.elim (fixed ⟨y,rfl⟩)

abbrev ResidualSheet (Id Party : Type) (V : X → Type) := Sheet (titleFields Id Party V)
variable (l u : ResidualSheet Id Party V)
local notation "P" => requiresValue terms xs q.reading s l u

def coherent32 :=
  (∀ k w y, P k w → P k y → w = y) ∧
  (∀ k w, P k w → (¬ ∃ i, freeColumn i = k) → ∀ t, C t k = w)

theorem merge32 (seed : (k : X) → V k) :
    (∃ t, ∀ k w, P k w → C t k = w) ↔
      coherent32 p q terms xs b other c a cut x onDay d m g acct s n z v l u := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨fun k w y hw hy => (h k w hw).symm.trans (h k y hy),
      fun k w hw fixed r' => (frozen32 p q b other c a cut x onDay d m g acct n z v r' t k fixed).trans (h k w hw)⟩
  rintro ⟨unique,matchCore⟩
  letI := Classical.propDecidable
  let t : (i : X) → V i := fun i =>
    if h : ∃ w, P (freeColumn i) w then Classical.choose h else seed i
  refine ⟨t,?_⟩
  intro k w hw
  by_cases free : ∃ i, freeColumn i = k
  · obtain ⟨i,rfl⟩ := free
    change t i = w
    have hex : ∃ y, P (freeColumn i) y := ⟨w,hw⟩
    dsimp [t]
    rw [dif_pos hex]
    exact unique _ _ _ (Classical.choose_spec hex) hw
  exact matchCore k w hw free t

end Obligations.Audit.BookFill
