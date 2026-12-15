import Audit.BookClaimFrame
namespace Obligations.Audit.BookClaimFrameRows
open BookFill BookClaimFrame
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
variable (fresh : BookBankGap.Case) (value : Option Int)
local notation "A₂" => withBank fresh value T
local notation "J₂" => withTitle p d m onDay cut g acct A₂
local notation "Y₂" => plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m J₂)))))
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open BookInside
open BookFill.Documents (isolated at_bank)


theorem outsideSame : outsideBank (Y) (Y₂) := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle
  repeat' apply one
  apply group
  intro j h off
  simp only [withBank,insertGroup,dif_neg off]

variable (r : Profile) (o : Full (grp.fields String Party (FinalValue endFile))) (y : BookBankGap.Field → Int)
theorem changeAll (ok : BookBankGap.possible fresh value r y) :
    allFit terms xs r (Y) o → allFit terms xs r (Y₂) (setBank o y) := by
  intro test j h head
  by_cases hit : ∃ i, bankRoot i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [at_bank p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct fresh value grp src endFile last i h]
    exact (bank_group_fit terms xs r fresh value (setBank o y)).mpr ok i
  rw [←outsideSame p q b other c out cut x comparison u f closed hearing pool cash onDay d m g acct
    bank gap grp src endFile last fresh value j h hit]
  exact Documents.unchanged _ (isolated p q b other c out cut x comparison u f closed hearing pool cash
    onDay d m g acct bank gap grp src endFile last j h) hit _ _ _ _ y (test j h head)

theorem retain {j : Paragraph} {a b : Item String Party (grp.fields String Party (FinalValue endFile)) j}
    (same : a = b) (off : ¬ ∃ i, bankRoot i = j) (silent : Documents.isolatedItem a)
    (v : (instanceAt j a.src.args).Outcome)
    (w : Witness (instanceAt j a.src.args).model (input a terms [] r) v)
    (row : ParagraphFields.extendsReport o (a.src.report v)) :
    ∃ x, (Witness (instanceAt j b.src.args).model (input b terms [] r) x ∧
      ParagraphFields.extendsReport (setBank o y) (b.src.report x)) ∧ HEq x v := by
  subst b
  refine ⟨v,⟨w,?_⟩,HEq.rfl⟩
  intro k l h
  rw [BookClaimFrame.other]
  · exact row k l h
  intro i e
  subst k
  rw [silent off v i] at h
  contradiction

theorem changeChoices (ok : BookBankGap.possible fresh value r y) (old : Picks (Y))
    (good : choiceOK terms r (Y) o old) :
    ∃ choices, choiceOK terms r (Y₂) (setBank o y) choices ∧
      ∀ j hj root, (¬ ∃ i, bankRoot i = j) → HEq (choices j hj root) (old j hj root) := by
  have step (j : Paragraph) (hj : missing j) (root : j ∈ roots) :
      ∃ x, (Witness (instanceAt j ((Y₂) j hj).src.args).model (input ((Y₂) j hj) terms [] r) x ∧
        ParagraphFields.extendsReport (setBank o y) (((Y₂) j hj).src.report x)) ∧
        ((¬ ∃ i, bankRoot i = j) → HEq x (old j hj root)) := by
    by_cases hit : ∃ i, bankRoot i = j
    · have initial : allFit terms [] r (Y) o := fun k h g => ⟨_,good k h g⟩
      obtain ⟨x,w⟩ := changeAll p q terms [] b other c out cut x comparison u f closed hearing pool cash
        onDay d m g acct bank gap grp src endFile last fresh value r o y ok initial j hj root
      exact ⟨x,w,fun no => False.elim (no hit)⟩
    have eq := outsideSame p q b other c out cut x comparison u f closed hearing pool cash
      onDay d m g acct bank gap grp src endFile last fresh value j hj hit
    obtain ⟨k,w,heq⟩ := retain terms grp endFile r o y eq hit
      (isolated p q b other c out cut x comparison u f closed hearing pool cash
        onDay d m g acct bank gap grp src endFile last j hj)
      _ (good j hj root).1 (good j hj root).2
    exact ⟨k,w,fun _ => heq⟩
  exact ⟨fun j h r => (step j h r).choose,fun j h r => (step j h r).choose_spec.1,
    fun j h r => (step j h r).choose_spec.2⟩


end Obligations.Audit.BookClaimFrameRows
