import Audit.BookBatchStable
namespace Obligations.Audit.BookFill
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
theorem all_static : staticRows Y := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank Block.add closeRows
  repeat' apply static_add
  all_goals try exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; cases i <;> exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; cases i <;> exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  apply static_group
  · intro i; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  intro i h
  exact ⟨fun _ _ => rfl,fun _ => rfl⟩

end Obligations.Audit.BookFill
