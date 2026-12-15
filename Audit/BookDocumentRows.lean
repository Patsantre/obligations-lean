import Audit.BookDocumentFields
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable {K : Type} [DecidableEq K] (grp : Block K) (src : grp.Source)
variable (endFile : Finale Party) (last : LastGroup grp)
local notation "S" => closeRows endFile grp last
local notation "T" => Block.add grp src S


local notation "A" => withBank bank gap T
local notation "J" => withTitle p d m onDay cut g acct A
local notation "Y" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m J)))))
local notation "D" => rest terms Y
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D
set_option maxHeartbeats 1500000
open IndependentGuarantee.BeneficiaryLiability (Shares)
open Identity (planOf runAt triple menu picks feasible Picks)
local notation "V" => Block.extend grp (FinalValue endFile)
local notation "BV" => bankFields String Party V

theorem isolated : isolatedRows Y := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank Block.add closeRows
  repeat' apply isolated_add
  all_goals try exact fun _ _ _ => rfl
  apply isolated_group
  · intro i; cases i <;> exact fun _ _ _ => rfl
  apply isolated_group
  · exact fun i off => False.elim (off ⟨i,rfl⟩)
  apply isolated_group
  · exact fun _ _ _ _ => rfl
  apply isolated_group
  · exact fun _ _ _ _ => rfl
  exact fun _ _ _ _ _ => rfl

private theorem skipAdded {Id Party X : Type} {VV : X → Type} {need : Paragraph → Prop}
    (k : Paragraph) (i : Item Id Party VV k) (s : Supply Id Party VV (exceptFor need k))
    (q : Paragraph) (h : need q) (e : q ≠ k) : add k i s q h = s q ⟨h,e⟩ := by
  simp only [add,dif_neg e]

private theorem skipGroup {Id Party X Idx : Type} {VV : X → Type} {need : Paragraph → Prop}
    (root : Idx → Paragraph) (items : ∀ k, Item Id Party VV (root k))
    (s : Supply Id Party VV (outside need root)) (q : Paragraph) (h : need q)
    (e : ¬ ∃ k, root k = q) : insertGroup root items s q h = s q ⟨h,e⟩ := by
  simp only [insertGroup,dif_neg e]


theorem at_bank (i : Bool) (hm : missing (bankRoot i)) :
    (Y) (bankRoot i) hm = bankItem bank gap V i := by
  have h := bankNeed i
  unfold plus withCharges withOffset withActor withBond withIV withTitle
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.1.2) ?_
  refine Eq.trans (skipAdded _ _ _ _ _ h.1.2) ?_
  refine Eq.trans (skipGroup _ _ _ _ _ h.2) ?_
  unfold withBank
  rw [inserted _ _ _ bankDistinct]


end Obligations.Audit.BookFill.Documents
