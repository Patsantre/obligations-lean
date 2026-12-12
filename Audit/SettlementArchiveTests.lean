import Audit.SettlementArchive
import Audit.SettlementRightsTests

namespace Obligations.Audit.SettlementArchiveTests
open SettlementArchive DocumentArchive SettlementRightsTests
open RecourseAllocation.Reimbursement
open SettlementSecurityTests (day7)
open SettlementPoolTests (ids)

def at7 : Surety.Moment := ⟨7,1⟩
def at8 : Surety.Moment := ⟨8,1⟩

def back (id cash : Nat) (t : Surety.Moment := at7) (i : Fin 2 := 1) : Doc 2 :=
  ⟨⟨t,i,none⟩,id,cash⟩

def pay (id cash : Nat) (t : Surety.Moment := at7) : Doc 2 :=
  ⟨⟨t,1,some 0⟩,id,cash⟩

def separateCheck := refunds day7 ids book contracts zero [0,1]
def jointCheck (xs : List (Doc 2)) (t : Surety.Moment) :=
  internal day7 ids book contracts zero [0,1] xs t halves

def records := [back 32 42 at8,back 31 8,back 31 8]
def transfers := [pay 32 12 at8,pay 31 8,pay 31 8]

set_option maxRecDepth 8192 in
theorem refunds_checked :
    separateCheck records at7 = true ∧ separateCheck records at8 = true ∧
    income records at7 1 = 8 ∧ income records at8 1 = 50 ∧
    separateCheck (back 33 1 at8 :: records) at7 = true ∧
    separateCheck (back 33 1 at8 :: records) at8 = false ∧
    separateCheck [back 31 11 at7 0] at7 = false ∧
    separateCheck [back 31 8,back 31 8 at7 0] at7 = false ∧
    separateCheck [back 31 8,back 31 9] at7 = false ∧
    separateCheck [back 31 8,back 31 8 at8] at7 = true ∧
    separateCheck [back 31 8,back 31 8 at8] at8 = false ∧
    separateCheck [back 31 8 ⟨6,1⟩] at7 = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem joint_checked :
    jointCheck transfers at7 = true ∧ jointCheck transfers at8 = true ∧
    atCut (events (batch transfers at7)) at7 1 0 = 8 ∧
    atCut (events (batch transfers at8)) at8 1 0 = 20 ∧
    jointCheck [pay 31 8,pay 32 13 at8] at7 = true ∧
    jointCheck [pay 31 8,pay 32 13 at8] at8 = false ∧
    jointCheck [pay 31 8,pay 32 8] at7 = true ∧
    jointCheck [pay 31 8,pay 31 9] at7 = false ∧
    jointCheck [pay 31 8,back 31 8] at7 = false ∧
    jointCheck [back 31 8] at7 = false ∧ separateCheck [pay 31 8] at7 = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
theorem cross_journals :
    separateCheck [back 100 8] at7 = false ∧ jointCheck [pay 100 8] at7 = false ∧
    separateCheck [back 20 10] at7 = false ∧ jointCheck [pay 20 10] at7 = false ∧
    separateCheck [back 21 5] at7 = false ∧ jointCheck [pay 21 5] at7 = false ∧
    SettlementSeries.total (receipts (batch records at8) ++ old day7 ids book) = 160 ∧
    SettlementSeries.total (receipts (batch transfers at8) ++ old day7 ids book) = 130 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SettlementArchiveTests
