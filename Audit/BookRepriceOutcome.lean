import Audit.BookRepriceSlice
import Audit.BookTraceLoanDueSlice
namespace Obligations.Audit.BookReprice
open BookLife BookFill.ChargeTests Surety Surety.Lifecycle Surety.Change Surety.Deadline
open BookFill.Intake.OriginTrace.Capital
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
variable (e : Edit) (xs : History)
local notation "L" => loaded e xs
local notation "B" => part e
local notation "D" => Linked.detailedPart L 8 endDate B

theorem principalOnly : Due.principalOnly L := by
  intro f h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem slice :
    ∃ a, (L).slice B 8 = .ok a ∧ Net.matchesPart L 8 endDate B a ∧
      a.actual = ⟨e.face - 1400,0⟩ := by
  let w := (B).windowAt {} firstDate .absent 7
  let empty : Slice := ⟨{},{},{},w⟩
  let cash : Amounts := ⟨(view e 7).debtor.principal - 1400,0⟩
  let unpaid := Band.mk 0 0
  let fee := protection (Linked.terms L) (L).key 1 .interest unpaid w 8 (L).filings (some endDate)
  have zero : fee = ⟨0,0⟩ :=
    Due.no_interest L 8 endDate (by decide) (principalOnly e xs) _ _ _ _ _
  let d := (view e 7).dueDates none 7
  have run : (L).slice B 8 =
      (if !d.debtor.any (· ≤ 7) then .ok empty
       else if !d.surety.any (· < 7) then .ok {empty with actual := cash}
       else .ok ⟨cash,⟨(D).confirmed,fee.confirmed⟩,⟨(D).undecided,fee.undecided⟩,w⟩) := by
    rfl
  have a : d.debtor = some 1 := (dueDate e).1
  have b : d.surety = some 1 := (dueDate e).2
  rw [run,a,b,zero]
  refine ⟨_,rfl,⟨rfl,rfl⟩,?_⟩
  exact congrArg (fun v => Amounts.mk (v-1400) 0) (terms e).1

def lowerCash := min 500 (D).confirmed
def possible := min 500 (BookBands.upper D)

theorem assess (n : Nat) :
    Net.assess L 8 {} ⟨n,0⟩ = .ok (min 500 n) := by
  rw [Nat.min_comm]
  have h := Net.assess_principal 8 {} n L (by rfl)
  have lim : (L).terms.remainingLimit 8 ((L).ledger.map Posting.receipt) = some 500 := rfl
  have gross : Net.gross (Net.effective L 8) (L).key (L).creditor 8 {} n = n := rfl
  rw [lim,gross] at h
  exact h

theorem finish_eq (main lo hi : Nat) :
    Net.finish L 8 {} ⟨⟨lo,0⟩,main,⟨hi,0⟩⟩ =
      .ok ⟨none,Money.paymentDuty "П" "К" id (min 500 lo),
        min 500 hi - min 500 lo,.continues⟩ := by
  have stand : ((L).succession.atDay (L).originalDebtor 8).standing = .continues := rfl
  simp only [Net.finish,stand,bne_self_eq_false,Bool.false_eq_true,if_false,
    pure,Except.pure,bind,Except.bind,assess,Amounts.mk.injEq,and_true]
  split
  · next h => subst hi; rfl
  rfl

theorem claim :
    (L).claims 8 = .ok ⟨none,Money.paymentDuty "П" "К" id (lowerCash e xs),
      possible e xs - lowerCash e xs,.continues⟩ := by
  have agree : Net.partsAgree L 8 endDate (L).tranches := by
    intro b mem
    obtain ⟨a,h,m,_⟩ := slice e xs
    have eq : b = B := by change b ∈ [part e] at mem; simpa using mem
    subst b
    exact ⟨a,h,m⟩
  obtain ⟨main,eq⟩ := Net.scan_exact L 8 endDate _ agree Net.zero
  simp only [Net.zero,Nat.zero_add] at eq
  have valid : Net.checkLoan L = .ok () := rfl
  rw [Net.claims_impl]
  simp only [valid,Net.zero,bind,Except.bind,eq,finish_eq]
  rfl

theorem result_eq : BookLife.result (facts e) xs =
    if possible e xs - lowerCash e xs = 0 then .amount (lowerCash e xs)
    else .uncertain (lowerCash e xs) (possible e xs - lowerCash e xs) := by
  unfold BookLife.result
  rw [load_eq]
  simp only [Except.bind,claim,BookLife.classify,Money.paymentDuty]
  by_cases h : lowerCash e xs = 0
  · rw [h]
  rw [if_neg h]; rfl

theorem bounds : lowerCash e xs ≤ possible e xs ∧ possible e xs ≤ limit e := by
  have h : BookBands.upper D ≤ protectedFace e - 1400 := by
    unfold BookBands.upper Linked.detailedPart
    rw [band,BookBands.protection_impl]
    exact protectionWithinUnpaid _ _ _
  unfold possible lowerCash limit
  unfold BookBands.upper at *
  omega

theorem determined (n : Nat) :
    BookLife.cap (BookLife.result (facts e) xs) = some n ↔
      lowerCash e xs = n ∧ possible e xs = n := by
  have h := (bounds e xs).1
  rw [result_eq]
  split <;> simp [BookLife.cap] <;> omega

end Obligations.Audit.BookReprice
