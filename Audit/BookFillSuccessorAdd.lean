import Audit.BookFillSuccessorFit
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

def balancedBefore :=
  let f := first p
  Security.totalBy f.returnedToSurety p.suretyPayment.day ≤ f.paid p.suretyPayment.day

theorem credit_exact (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (initial : balancedBefore p) (sale : Realized p q terms out cut day amount pool cash onDay d) :
    exactCredit p b d := by
  have eq := (Surety.distributionConserves _ _ _ _ sale.split).2.2
  rw [← sale.start] at eq
  have h := (PaymentSuretyConsistency.surety_principal_transfer (first p)
    p.suretyPayment.day p.suretyPayment.day (min p.suretyPayment.amount b)).2.2.2 initial
  rw [if_pos (Nat.le_refl _)] at h
  unfold exactCredit
  rw [Nat.add_comm,eq,computed p out a b run before after]
  exact h

def extendIV (tail : (k : X) → V k) : (j : SuccessorKey ⊕ X) → successorValue Id Party V j
  | .inl k => ledgerIV p b d m cut k
  | .inr k => tail k

def afterFinance := exceptFor afterSale financeRoot
def afterResale := exceptFor afterFinance resaleRoot
def afterLetter := exceptFor afterResale letterRoot
def afterIV := exceptFor afterLetter defenceRoot

theorem wantFinance : afterSale financeRoot := (sales_exact ..).mp rfl
theorem wantResale : afterFinance resaleRoot := ⟨(sales_exact ..).mp rfl,by intro bad; cases bad⟩
theorem wantLetter : afterResale letterRoot :=
  ⟨⟨(sales_exact ..).mp rfl,by intro bad; cases bad⟩,by intro bad; cases bad⟩
theorem wantDefence : afterLetter defenceRoot :=
  ⟨⟨⟨(sales_exact ..).mp rfl,by intro bad; cases bad⟩,by intro bad; cases bad⟩,by intro bad; cases bad⟩

variable (s : Supply Id Party (ivFields Id Party V) afterIV)
noncomputable def withIV : Supply Id Party (ivFields Id Party V) afterSale :=
  add financeRoot (financeItem p b m V) (add resaleRoot (resaleItem p d m V)
    (add letterRoot (letterItem p m V) (add defenceRoot (defenceItem m cut V) s)))

theorem iv_all_ready (ok : ResaleOK p d m onDay cut) :
    allReady terms xs q.reading (withIV p b cut d m s) ↔ allReady terms xs q.reading s := by
  obtain ⟨v,w,y,z⟩ := iv_ready (V := V) p terms xs b d m onDay cut q.reading ok
  unfold withIV
  rw [add_ready financeRoot _ _ terms xs q.reading wantFinance (leader_root financeRoot),
    add_ready resaleRoot _ _ terms xs q.reading wantResale (leader_root resaleRoot),
    add_ready letterRoot _ _ terms xs q.reading wantLetter (leader_root letterRoot),
    add_ready defenceRoot _ _ terms xs q.reading wantDefence (leader_root defenceRoot),
    and_iff_right v,and_iff_right w,and_iff_right y,and_iff_right z]

theorem iv_all_fit (o : Full (ivFields Id Party V)) :
    allFit terms xs q.reading (withIV p b cut d m s) o ↔
      fitsIV p terms xs b d m cut q.reading o ∧ allFit terms xs q.reading s o := by
  unfold withIV fitsIV
  rw [add_fits financeRoot _ _ terms xs q.reading wantFinance (leader_root financeRoot),
    add_fits resaleRoot _ _ terms xs q.reading wantResale (leader_root resaleRoot),
    add_fits letterRoot _ _ terms xs q.reading wantLetter (leader_root letterRoot),
    add_fits defenceRoot _ _ terms xs q.reading wantDefence (leader_root defenceRoot)]
  simp only [and_assoc]

end Obligations.Audit.BookFill
