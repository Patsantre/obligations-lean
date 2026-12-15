import Audit.BookClaimRevisedCosts
namespace Obligations.Audit.BookClaimRevisedBank
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookClaimCausation (distribution)
open BookShareHistory (legal Schedule)
open BookBankGap BookReadings
open BookUnified (ledger105)
open BookCashBankTests (award2 check2)
open BookSameData (Expenses)
open BookClaimRevisedCosts (accepted)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

variable (f : Schedule) (n : Nat)

theorem limit : 450-n ≤ ledger105.contract.paid := Nat.sub_le _ _

def account := fromLedger ledger105 award2 (450-n) none (limit n) (by intro _ bad; contradiction)
def delta := ((distribution f n).bank : Int)
def fields := sheet (distribution f n) (0,0)

theorem fits (h : legal 450 f) :
    possible (account n) (some (delta f n)) sarbash (fields f n) := by
  have ok := BookClaimRevisedCosts.allocated f n h
  rw [Nat.min_eq_right (show 450-n ≤ 450 by omega),GuaranteeLossConsistency.allocation_proved] at ok
  apply (ledger_range ledger105 award2 (450-n) none check2.2.2.2.2.2.2.2 (delta f n)
    sarbash (limit n) (by intro _ bad; contradiction) _).mpr
  refine ⟨distribution f n,GuaranteeLossConsistency.loss_witness _ (account n).admissible _
    ⟨ok,?_⟩,?_,rfl,?_,rfl⟩
  · intro _ bad; contradiction
  · have eq := ok.1
    change (distribution f n).bank + (distribution f n).principal + 0 = 450-n at eq
    exact eq
  change delta f n - 0 = delta f n
  omega

theorem unique (h : legal 450 f) (o : Field → Int) :
    possible (account n) (some (delta f n)) sarbash o ↔ o = fields f n := by
  constructor
  · intro ok
    exact ledger_unique ledger105 award2 (450-n) none check2.2.2.2.2.2.2.2 (delta f n)
      sarbash (limit n) (by intro _ bad; contradiction) _ _ ok (fits f n h)
  rintro rfl
  exact fits f n h

theorem passes_check (h : legal 450 f) : passes (account n) (delta f n) = true := by
  obtain ⟨s,v,a,_⟩ := (range_exact ..).mp (fits f n h)
  exact (test_exact _ _ sarbash).mpr ((works_exact ..).mpr ⟨s,v,a⟩)

theorem total (h : legal 450 f) :
    (fields f n .bank + fields f n .principal) = ((450-n : Nat) : Int) := by
  have l := BookShareHistory.limits 450 f h (450-n) 420 (by omega) (by decide)
  change ((450-n-f (450-n) 420 : Nat) : Int) + f (450-n) 420 = _
  omega

theorem same (h : legal 450 f) :
    fields f n = fields f 400 ↔ n = 400 := by
  constructor
  · intro eq
    have a := total f n h
    rw [eq,total f 400 h] at a
    omega
  rintro rfl
  rfl

variable (e : Expenses) (u v : Nat) (o : Field → Int)

def linked :=
  o = fields f n ∧ accepted f n e u v ∧
  ∃ i j, BookAnnex.cost e.g e.x e.a = some i ∧ BookAnnex.cost e.g e.y e.b = some j ∧
    o .bank + i = (u : Int) ∧ o .principal + j = (v : Int) ∧
    u+v = 450-n+i+j

theorem reconcile (h : legal 450 f) (ok : accepted f n e u v)
    (yes : possible (account n) (some (delta f n)) sarbash o) : linked f n e u v o := by
  obtain rfl := (unique f n h o).mp yes
  obtain ⟨i,j,x,y,rfl,rfl⟩ := (BookClaimRevisedCosts.costs f n h e u v).mp ok
  refine ⟨rfl,ok,i,j,x,y,(Int.ofNat_add _ _).symm,(Int.ofNat_add _ _).symm,?_⟩
  have eq := total f n h
  change ((distribution f n).bank : Int) + (distribution f n).principal = _ at eq
  omega

end Obligations.Audit.BookClaimRevisedBank
