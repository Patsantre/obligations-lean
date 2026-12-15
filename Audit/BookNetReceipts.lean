import Audit.BookPaths
import Audit.PaymentPriorityReadings
namespace Obligations.Audit.BookNetReceipts
open PaymentComponents
open BookAfterCut BookAfterCutOrder
open BookSameData (minorFile firstDay bill)
open BookFill.ChargeTests (endDate)
open Security
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Receipt where
  day : Nat
  cash : Nat
  order : Priority

def next (d : Debt) (x : Receipt) := (d.settle x.cash x.order).remaining
def applied (d : Debt) (x : Receipt) := d.principal - (next d x).principal
def post (d : Debt) : List Receipt → History
  | [] => []
  | x::xs => ⟨x.day,applied d x⟩ :: post (next d x) xs

def ordered (day : Nat) : List Receipt → Prop
  | [] => True
  | x::xs => day ≤ x.day ∧ ordered x.day xs

def balance (d : Debt) (t : Nat) : List Receipt → Debt
  | [] => d
  | x::xs => if x.day ≤ t then balance (next d x) t xs else d

def cashBy (t : Nat) : List Receipt → Nat
  | [] => 0
  | x::xs => if x.day ≤ t then x.cash + cashBy t xs else 0

def excess (d : Debt) (t : Nat) : List Receipt → Nat
  | [] => 0
  | x::xs => if x.day ≤ t then (d.settle x.cash x.order).unapplied + excess (next d x) t xs else 0

variable (d : Debt) (xs : List Receipt) (t : Nat)

theorem conservation :
    (balance d t xs).total + cashBy t xs = d.total + excess d t xs ∧
    excess d t xs = cashBy t xs - d.total := by
  induction xs generalizing d with
  | nil => simp [balance,cashBy,excess]
  | cons x xs ih =>
    have h := ih (next d x)
    have e : (next d x).total + x.cash = d.total + (d.settle x.cash x.order).unapplied :=
      settlementConserves ..
    have q := (lastInLine d x.cash x.order).2
    simp only [balance,cashBy,excess]
    split <;> omega

theorem dates (b : Nat) (ok : ordered b xs) :
    ∀ p ∈ post d xs, b ≤ p.day := by
  induction xs generalizing d b with
  | nil => simp [post]
  | cons x xs ih =>
    rw [ordered] at ok
    intro p h
    rcases List.mem_cons.mp h with rfl|m
    · exact ok.1
    exact Nat.le_trans ok.1 (ih _ _ ok.2 p m)

theorem net (b : Nat) (ok : ordered b xs) :
    totalBy (post d xs) t + (balance d t xs).principal = d.principal := by
  induction xs generalizing d b with
  | nil => exact Nat.zero_add _
  | cons x xs ih =>
    rw [ordered] at ok
    rw [post,add,balance]
    simp only
    split
    · have h := ih (next d x) _ ok.2
      have bound : (next d x).principal ≤ d.principal := remainingPrincipalBound ..
      unfold applied
      omega
    · rename_i late
      have none (ps : History) (h : ∀ p ∈ ps, x.day ≤ p.day) : totalBy ps t = 0 := by
        induction ps with
        | nil => rfl
        | cons y ys step =>
          have l := h y (by simp)
          rw [add,if_neg (by omega),step (fun p m => h p (List.mem_cons_of_mem _ m))]
      rw [none _ (dates _ _ _ ok.2)]
      simp

def proper (xs : List Receipt) := ordered (endDate.day+1) xs

theorem after (ok : proper xs) : fresh (post d xs) :=
  dates d xs _ ok

theorem posted (z : BookSameData.Facts) (ok : proper xs) :
    totalBy (loan z (post d xs) t).payments t + (balance d t xs).principal =
      totalBy (past z).payments t + d.principal := by
  have vis (ps : History) (fr : fresh ps) : totalBy (visible ps t) t = totalBy ps t := by
    unfold visible
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have h := fr p (by simp)
      have k := ih (fun a m => fr a (List.mem_cons_of_mem _ m))
      rw [List.filter,add]
      by_cases l : p.day ≤ t
      · simp only [decide_eq_true (And.intro h l),if_true,add,if_pos l,k]
      have no : ¬(endDate.day < p.day ∧ p.day ≤ t) := fun q => l q.2
      simp only [decide_eq_false no,Bool.false_eq_true,if_false,if_neg l,k,Nat.zero_add]
  rw [totals,vis _ (after d xs ok)]
  have h := net d xs t _ ok
  omega

def ordinary (a : Debt) := a.costs + a.useInterest + a.principal

theorem ordinaryLeft : ordinary (balance d t xs) = ordinary d - cashBy t xs := by
  induction xs generalizing d with
  | nil => simp [balance,cashBy]
  | cons x xs ih =>
    simp only [balance,cashBy]
    split
    · rw [ih]
      have h := settlementConserves d x.cash x.order
      obtain ⟨a,b⟩ := lastInLine d x.cash x.order
      unfold next ordinary
      unfold Debt.total at h b
      omega
    simp

theorem bounds :
    d.principal - cashBy t xs ≤ (balance d t xs).principal ∧
    (balance d t xs).principal ≤ d.principal - (cashBy t xs - (d.costs + d.useInterest)) := by
  have upper : (balance d t xs).principal ≤ d.principal := by
    induction xs generalizing d with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [balance]
      split
      · exact Nat.le_trans (ih _) (remainingPrincipalBound _ _ _)
      exact Nat.le_refl _
  have h := ordinaryLeft d xs t
  unfold ordinary at h
  refine ⟨?_,by omega⟩
  clear h upper
  induction xs generalizing d with
  | nil => simp [balance,cashBy]
  | cons x xs ih =>
    simp only [balance,cashBy]
    split
    · have b := ih (next d x)
      have eq : (next d x).principal = d.principal -
          (x.cash - PerformanceCostConsistency.earlier d x.order .principal) :=
        PerformanceCostConsistency.component_balance d x.cash x.order .principal
      omega
    omega

def first : Priority := ⟨.principal,.costs,.useInterest,by decide⟩
def reorder (p : Priority) := xs.map fun x => {x with order := p}

theorem extremes :
    (balance d t (reorder xs first)).principal = d.principal - cashBy t xs ∧
    (balance d t (reorder xs statutory)).principal =
      d.principal - (cashBy t xs - (d.costs + d.useInterest)) := by
  induction xs generalizing d with
  | nil => simp [reorder,balance,cashBy]
  | cons x xs ih =>
    simp only [reorder,List.map,balance,cashBy]
    split
    · unfold reorder at ih
      rw [(ih _).1,(ih _).2]
      have l : (next d {x with order := first}).principal = d.principal - x.cash := rfl
      rw [l]
      have a := statutoryPrincipal d x.cash
      have b : (d.settle x.cash).remaining.costs = d.costs - x.cash := rfl
      have c : (d.settle x.cash).remaining.useInterest = d.useInterest - (x.cash - d.costs) := rfl
      dsimp only [next]
      rw [a,b,c]
      omega
    simp

def sameCash (ys : List Receipt) := xs.map (fun x => (x.day,x.cash)) = ys.map (fun x => (x.day,x.cash))

theorem invariant :
    (∀ ys, sameCash xs ys → (balance d t ys).principal = (balance d t xs).principal) ↔
    cashBy t xs = 0 ∨ d.principal = 0 ∨ d.costs + d.useInterest = 0 ∨ ordinary d ≤ cashBy t xs := by
  constructor
  · intro h
    have eq (p) : sameCash xs (reorder xs p) := by simp [sameCash,reorder,Function.comp_def]
    have l := h _ (eq first)
    have u := h _ (eq statutory)
    obtain ⟨a,b⟩ := extremes d xs t
    unfold ordinary
    omega
  intro h ys k
  have eq : cashBy t xs = cashBy t ys := by
    clear h
    unfold sameCash at k
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at k
      | cons y ys =>
        simp at k
        simp [cashBy,k.1.1,k.1.2,ih ys k.2]
  have a := bounds d xs t
  have b := bounds d ys t
  unfold ordinary at h
  omega

def linked (z : BookSameData.Facts) :=
  d.principal + totalBy (past z).payments endDate.day = (past z).principal

open BookPaths (Item solution safe)
variable {I : Type} {z : BookSameData.Facts}
theorem joint105 (start : BookSameData.View z) (ok : proper xs) (link : linked d z)
    (a : I → Item z (post d xs)) (r : Policy) (e : BookSameData.Expenses)
    (rows : List BookShareHistory.Row) (points : List BookBeneficiary.Point) :
    ((∀ day, totalBy (loan z (post d xs) day).payments day + (balance d day xs).principal =
      totalBy (past z).payments day + d.principal) ∧
      (past z).principal = d.principal + totalBy (past z).payments endDate.day ∧
      ∃ f, solution a r e rows points f) ↔
    (∀ p ∈ points, p.reimbursed ≤ 420) ∧
    BookShareHistory.check 450 (rows ++ BookShareHistory.entries points) = true ∧
    BookSameData.determined e ∧ safe a r := by
  rw [BookPaths.joint105 _ _ _ _ _ start]
  constructor
  · rintro ⟨_,_,⟨_,h,b,k⟩,q⟩
    exact ⟨h,b,k,q⟩
  rintro ⟨h,b,k,q⟩
  exact ⟨fun day => posted _ _ day _ ok,Eq.symm link,⟨after _ _ ok,h,b,k⟩,q⟩

def opening : Debt := ⟨50,100,700,20⟩
def payment (p : Priority) := [Receipt.mk 9 400 p]
def dayS : Day minorFile (post opening (payment statutory)) := ⟨9,450,by decide,rfl⟩
def dayP : Day minorFile (post opening (payment first)) := ⟨9,300,by decide,rfl⟩

open BookEditionsTests (points doc)
open BookEditionsCase (robust one background)
theorem example105 (r : Policy) :
    linked opening minorFile ∧ proper (payment statutory) ∧ proper (payment first) ∧
    totalBy (post opening (payment statutory)) 9 = 250 ∧
    totalBy (post opening (payment first)) 9 = 400 ∧
    robust bill [] points r (one dayS [doc 7 500 []] 400) ∧
    ¬ robust bill [] points r (one dayP [doc 7 500 []] 400) := by
  have bg : background bill [] points (post opening (payment statutory)) :=
    ⟨after _ _ ⟨by decide,trivial⟩,BookEditionsTests.base.2⟩
  rw [BookEditionsCase.interval105 _ _ _ _ firstDay,
    BookEditionsCase.interval105 _ _ _ _ firstDay]
  refine ⟨rfl,⟨by decide,trivial⟩,⟨by decide,trivial⟩,rfl,rfl,⟨bg,?_,?_⟩,?_⟩
  · change 0 ≤ 400
    decide
  · change 400 ≤ 450
    decide
  rintro ⟨_,_,h⟩
  exact (by decide : ¬400 ≤ 300) h

end Obligations.Audit.BookNetReceipts
