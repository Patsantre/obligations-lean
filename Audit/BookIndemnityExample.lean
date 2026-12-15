import Audit.BookIndemnityQuery
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookSync (history key file freeze)
open BookCaseKey (second)
open BookUnified (solutions firstRecord)

def ledger (paidBefore : Nat) : Accounts := fun _ => ⟨"поставка","фонд",290,paidBefore⟩
def receipts (x y : Option Nat) : Option Unit → Voucher
  | none => ⟨"A","цена",450,x⟩
  | some _ => ⟨"B","цена",450,y⟩

def pair (x y : Option Nat) := entries (second 15) (receipts x y) [()]

def claim (d : Int) (prior : Nat) (x y : Option Nat) (f : Allocation) :=
  joint (second 15) (freeze false) key file history d (receipts x y) (ledger prior) f

theorem pair_iff (d : Int) (prior : Nat) (x y : Option Nat) (f : Allocation) :
    claim d prior x y f ↔ d ∈ solutions [firstRecord] ∧ settled (ledger prior) (pair x y) f := by
  rw [claim,joint_iff _ _ _ _ _ _ _ _ _ (entries_exact _ _ [()] (by intros; simp)),
    BookCaseKey.document105,BookCaseKey.distinct105]
  rfl

def left (x : Option Nat) : Line :=
  ⟨"A",⟨("банк","г","т","поставка","наследник","фонд",⟨19,3⟩),450,"цена",450⟩,x⟩
def right (y : Option Nat) : Line :=
  ⟨"B",⟨("банк","г-2","т","поставка","наследник","фонд",⟨19,3⟩),450,"цена",450⟩,y⟩

theorem actual_docs (x y : Option Nat) : pair x y = [left x,right y] := rfl

theorem canonical (x y : Option Nat) : compact (pair x y) = [left x,right y] := by
  rw [actual_docs]
  cases x <;> cases y <;> rfl

theorem pair_total (x y : Option Nat) (f : Line → Nat) :
    total "цена" f (compact (pair x y)) = f (left x) + f (right y) := by
  rw [canonical]
  rfl

theorem receipt_sum (d : Int) (prior : Nat) (x y : Option Nat) (f : Allocation)
    (h : claim d prior x y f) :
    prior ≤ 290 ∧ prior + f "A" + f "B" = 290 ∧
      report (ledger prior) (pair x y) "цена" f = ⟨900,900,290-prior,610+prior,0⟩ := by
  have good := ((pair_iff ..).mp h).2
  have hit : left x ∈ pair x y := by rw [actual_docs]; exact .head _
  have cap : prior ≤ 290 := (good.1.2.1 _ hit).2.2.1
  have eq := ((correspondence ..).mp good).2.2 "цена"
  rw [required,pair_total,pair_total] at eq
  change f "A" + f "B" = min (290 - prior) 900 at eq
  refine ⟨cap,by omega,?_⟩
  unfold report
  simp only [pair_total,atKey,cash,gross,left,right,room,ledger]
  rw [show f "A" + f "B" = 290 - prior from by omega]
  simp only [Summary.mk.injEq]
  exact ⟨trivial,trivial,trivial,by omega,by omega⟩

end Obligations.Audit.BookIndemnity
