import Audit.AllocationScoped
import Audit.AllocationBookTests

namespace Obligations.Audit.AllocationGroupTests
open Consistency Composition AllocationSearch AllocationUses AllocationSecurity
open AllocationGroups AllocationScoped
open AllocationBookTests (History Reading facts decision demand loss account)

inductive Field where | bank | principal | surety | penalty | filing | balance
  deriving DecidableEq

def damages (n : Nat) : Group Field := ([.bank,.principal,.surety],n)
def rest (m : Nat) : Group Field := ([.penalty,.filing,.balance],m)
def groups (n m : Nat) := [damages n,rest m]
def base : Bounds Field := ⟨fun _ => 0,fun _ => 100⟩
def a := facts 6 .bookGap

inductive Rule where | split | court | demandBound | charge
def rules := [Rule.split,.court,.demandBound,.charge]

def uses (n : Nat) : Rule → Use Field History Reading
  | .split => localize base (damages n) (AllocationSplit.use base .bank .principal .surety loss)
  | .court => courtUse base .penalty decision
  | .demandBound => filing base .filing demand
  | .charge => chargeUse base .balance account

def rows (n : Nat) : Rule → List (Bounds Field)
  | .split => [restrict base (damages n)
      (AllocationSplit.row base .bank .principal .surety n a.history.damage)]
  | .court => [sanction base .penalty (range (decision a))]
  | .demandBound => [filed base .filing a.history.demand]
  | .charge => balances base .balance a.history.account

theorem represents (n m : Nat) (j : Rule) :
    Describes (groups n m) base a (uses n j) (rows n j) := by
  cases j with
  | split =>
    exact transfer _ base a (damages n) (.head _) _ [_]
      (AllocationSplit.represents base .bank .principal .surety loss n a
        ⟨by change 7 ≤ 9; decide,fun _ h => by contradiction⟩)
  | court =>
    exact ordinary _ _ _ _ _
      (sanction_ok _ _ base .penalty a decision (by simp [fields,groups,damages,rest]) ⟨rfl,rfl⟩)
  | demandBound =>
    exact ordinary _ _ _ _ _
      (filing_ok _ _ base .filing a demand (by simp [fields,groups,damages,rest]))
  | charge =>
    exact ordinary _ _ _ _ _
      (charge_ok _ _ base .balance a account (by simp [fields,groups,damages,rest]))

def plans (n m : Nat) := AllocationGroups.search (groups n m) (rows n) rules base

theorem certified (n m : Nat) :
    (∀ x ∈ plans n m, Full (groups n m) base a (uses n) x) ∧
    ((∃ x, x ∈ plans n m) ↔ ∃ x, Full (groups n m) base a (uses n) x) :=
  exact_search _ _ _ _ _ (by simp [fields,groups,damages,rest,ReturnCapacity.distinct])
    rules (fun j _ => by cases j <;> simp [rules]) (fun j _ => represents n m j)

def report (x : Field → Nat) :=
  (x .bank,x .principal,x .surety,x .penalty,x .filing,x .balance)

theorem same_total :
    amount (groups 7 14) = amount (groups 9 12) ∧
    (plans 7 14).map report = [(4,3,0,5,4,5),(4,3,0,1,3,10)] ∧ plans 9 12 = [] :=
  ⟨rfl,rfl,rfl⟩

theorem fixed_loss (n m : Nat) (x : Field → Nat) (h : Full (groups n m) base a (uses n) x) :
    n = 7 := by
  obtain ⟨fit,_,each⟩ := (AllocationUses.lift ..).mpr h.2
  obtain ⟨v,w,link⟩ := each .split trivial
  have localFit := (inside (groups n m) base (damages n) (.head _) x fit
    (AllocationSplit.triple base .bank .principal .surety v)).mp link
  have eq := (AllocationSplit.triple_ok base .bank .principal .surety x
    (fun i mi => fit i (subset _ (damages n) (.head _) i mi)) v).mp localFit
  have bal := h.1 (damages n) (.head _)
  have size : v.total = 7 := w.1.1.1
  rw [← eq] at size
  simp only [damages,ReturnCapacity.sum] at bal
  simp only [AllocationSplit.read,IndependentGuarantee.BeneficiaryLiability.Shares.total] at size
  omega

theorem bounds (m : Nat) (x : Field → Nat) (h : Full (groups 7 m) base a (uses 7) x) :
    9 ≤ m ∧ m ≤ 21 := by
  obtain ⟨fit,_,each⟩ := (AllocationUses.lift ..).mpr h.2
  have one (j : Rule) := (represents 7 m j x fit h.1).mp (each j)
  have c := one .court
  have d := one .demandBound
  have b := one .charge
  change ∃ r ∈ [point base .balance 5,point base .balance 10], Fits _ r x at b
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] at c d
  have hc : 1 ≤ x .penalty ∧ x .penalty ≤ 5 := c .penalty (by simp [groups,fields,damages,rest])
  have hd : 3 ≤ x .filing ∧ x .filing ≤ 6 := d .filing (by simp [groups,fields,damages,rest])
  have bal := h.1 (rest m) (by simp [groups])
  simp only [rest,ReturnCapacity.sum] at bal
  obtain ⟨r,mem,w⟩ := b
  have hb := w .balance (by simp [groups,fields,damages,rest])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp [point,band] at hb <;> omega

theorem possible (m : Nat) (lo : 9 ≤ m) (hi : m ≤ 21) : ∃ x, x ∈ plans 7 m := by
  have check : (List.range 13).all (fun k => !(plans 7 (9+k)).isEmpty) = true := by rfl
  have mem : m-9 ∈ List.range 13 := by
    change m-9 ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12]
    simp only [List.mem_cons,List.not_mem_nil]
    omega
  have ok := List.all_eq_true.mp check (m-9) mem
  rw [show 9 + (m-9) = m by omega] at ok
  cases h : plans 7 m with
  | nil => rw [h] at ok; contradiction
  | cons x xs => exact ⟨x,.head _⟩

theorem classification (n m : Nat) :
    (∃ x, Full (groups n m) base a (uses n) x) ↔ n = 7 ∧ 9 ≤ m ∧ m ≤ 21 := by
  constructor
  · rintro ⟨x,h⟩
    have e := fixed_loss n m x h
    subst n
    exact ⟨rfl,bounds m x h⟩
  · rintro ⟨rfl,l,u⟩
    exact (certified _ _).2.mp (possible m l u)

end Obligations.Audit.AllocationGroupTests
