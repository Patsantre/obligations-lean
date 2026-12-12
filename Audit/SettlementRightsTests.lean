import Audit.SettlementPoolTests
import Audit.SettlementContribution

namespace Obligations.Audit.SettlementRightsTests
open Consistency Composition SettlementBook SettlementPool MultipleSureties
open SettlementContribution RecourseAllocation.Reimbursement
open SettlementSecurityTests (day7)
open SettlementPoolTests (ids)

def contracts (i : Fin 2) : Cover Nat String :=
  ⟨{day7.history.file.terms with id := 7+i.val, totalPaymentLimit := some 100, surety := if i = 0 then "первый" else "второй"}, {}, none, ⟨60,60,60,0⟩⟩

def book : List (Entry (Fin 2)) := [⟨1,21,60⟩,⟨0,20,10⟩]
def zero : Fin 2 → Nat := fun _ => 0
def halves : Fin 2 → Nat := fun _ => 30
def transfer (qty : Nat) : Payments 2 2 :=
  fun i j => if i = 1 ∧ j = 0 then qty else 0
def events : List (Transfer 2 2) := [⟨1,0,8,⟨7,1⟩⟩,⟨1,0,13,⟨8,1⟩⟩]

def read (prev : Payments 2 2) :=
  SettlementContribution.review day7 ids book contracts zero .joint halves prev [0,1]

theorem roster : Roster [(0 : Fin 2),1] := by
  intro i
  have two : i = 0 ∨ i = 1 := by omega
  rcases two with rfl | rfl <;> rfl

set_option maxRecDepth 8192 in
theorem regress :
    read (transfer 8) = true ∧ read (transfer 20) = true ∧ read (transfer 21) = false ∧
    read (atCut events ⟨7,1⟩) = true ∧ read (atCut events ⟨8,1⟩) = false ∧
    read (fun i j => transfer 8 j i) = false ∧
    review day7 ids book contracts zero .separate halves (transfer 8) [0,1] = false ∧
    review day7 ids book contracts zero .joint (fun _ => 35) (transfer 8) [0,1] = false ∧
    review day7 ids [⟨0,20,10⟩] contracts zero .joint (fun _ => 5) (transfer 0) [0,1] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def lines := rows 60 (room contracts zero) book

set_option maxRecDepth 8192 in
theorem verified : ∃ o, Joint day7 ids book contracts zero o lines :=
  (SettlementPool.exact day7 ids book contracts _ zero roster lines).mp rfl

theorem outstanding (z : Nat) :
    (∃ p : RecourseAllocation.Allocation (need lines halves) (capacity lines halves),
      (∀ i j, transfer 8 i j ≤ p.amount i j) ∧ p.amount 1 0 - transfer 8 1 0 = z) ↔ z = 12 := by
  rw [interval_exact lines .joint halves (transfer 8) 60 rfl]
  change 12 ≤ z ∧ z ≤ 12 ↔ _
  omega

def updated (i : Fin 2) (returns : List RecipientPayment.AmountOnDay) :=
  let f := posted day7 [⟨⟨7,⟨40,0⟩⟩,0⟩]
  SettlementTransfer.view contracts (SettlementTransfer.write contracts 7 f lines) i returns

set_option maxRecDepth 8192 in
theorem separate :
    (updated 0 []).paid 7 = 10 ∧ (updated 1 []).paid 7 = 50 ∧
    SettlementSecurity.principal (updated 0 []) 7 = 0 ∧
    (updated 1 [⟨7,8⟩,⟨8,10⟩]).unreimbursed 7 = 42 ∧
    (updated 1 [⟨7,8⟩]).againstDebtor 7 8 (.originalTerms 0) = .ok none ∧
    (updated 1 [⟨7,8⟩]).againstDebtor 7 7 (.originalTerms 0) =
      .ok (some ⟨"компания","второй",.perform 42⟩) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def timeline := through day7 ids book contracts zero .joint halves [0,1]

set_option maxRecDepth 8192 in
theorem dates :
    timeline events ⟨7,0⟩ = true ∧ timeline events ⟨7,1⟩ = true ∧
    timeline events ⟨8,0⟩ = true ∧ timeline events ⟨8,1⟩ = false ∧
    timeline [⟨1,0,8,⟨6,0⟩⟩] ⟨7,1⟩ = false ∧
    timeline [] ⟨6,0⟩ = false ∧
    timeline [⟨1,0,8,⟨7,1⟩⟩,⟨1,0,12,⟨7,1⟩⟩] ⟨7,1⟩ = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SettlementRightsTests
