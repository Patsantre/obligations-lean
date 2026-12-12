import Audit.NovationSurety

namespace Obligations.Audit.MultipleSureties
open Consistency Surety

/-- Наша реконструкция. В каждом шаге сначала учитывается поступление от
должника (возможно нулевое), затем от указанного поручителя. Суммы приведены
к одной единице. Условия и возражения за время последовательности неизменны. -/
structure Payment (I : Type) where
  payer : I
  debtor : Nat
  cash : Nat

structure Row (I : Type) where
  payment : Payment I
  fromDebtor : Nat
  question : SuretyConsistency.RepeatHistory
  opening : Nat

variable {I P : Type}

def Row.split (r : Row I) := splitPayment r.question.cash r.question.beforeDebtor r.question.afterDebtor
def Row.credit (r : Row I) := r.split.creditedFromSurety
def Row.extra (r : Row I) := r.split.excess + (r.payment.debtor - r.fromDebtor)

def record (balance : Nat) (room : I → Nat) (p : Payment I) : Row I :=
  ⟨p,min balance p.debtor,⟨p.cash,min balance (room p.payer),min (balance-p.debtor) (room p.payer)⟩,balance⟩

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

variable [DecidableEq I]

def byPayer (f : α → I) (value : α → Nat) (xs : List α) (i : I) :=
  total (fun x => if f x = i then value x else 0) xs

def paid (xs : List (Row I)) := byPayer (fun r => r.payment.payer) Row.credit xs
def offered (xs : List (Payment I)) := byPayer Payment.payer Payment.cash xs

def journal (balance : Nat) (room : I → Nat) : List (Payment I) → List (Row I)
  | [] => []
  | p :: ps =>
    let r := record balance room p
    r :: journal (balance - p.debtor - r.credit)
      (fun i => room i - if p.payer = i then r.credit else 0) ps

def left (balance : Nat) (rs : List (Row I)) :=
  balance - total Row.fromDebtor rs - total Row.credit rs

theorem documents (b : Nat) (room : I → Nat) (ps : List (Payment I)) :
    (journal b room ps).map Row.payment = ps := by
  induction ps generalizing b room with
  | nil => rfl
  | cons p ps ih => simp [journal,ih,record]

private theorem arithmetic (b a m k : Nat) :
    let d := min b a
    let c := min m (min (b-a) k)
    let n := b-a-c
    d + c + n = b ∧ d + c + ((m-c) + (a-d)) = a + m ∧
    c ≤ m ∧ c ≤ k ∧ (0 < n → d = a ∧ c = min m k) := by
  dsimp only
  omega

private theorem next_left (b d c n u v : Nat) (eq : d+c+n = b) :
    b - (d+u) - (c+v) = n-u-v := by omega

private theorem add_bound (c m k y z : Nat) (mc : c ≤ m) (kc : c ≤ k)
    (hy : y ≤ min (k-c) z) : c+y ≤ min k (m+z) := by omega

private theorem add_eq (m k z : Nat) :
    min m k + min (k - min m k) z = min k (m+z) := by omega

theorem balanced (b : Nat) (room : I → Nat) (ps : List (Payment I)) :
    let rs := journal b room ps
    total Row.fromDebtor rs + total Row.credit rs + left b rs = b ∧
    total Row.fromDebtor rs + total Row.credit rs + total Row.extra rs =
      total Payment.debtor ps + total Payment.cash ps ∧
    (∀ i, paid rs i ≤ min (room i) (offered ps i)) ∧
    (0 < left b rs → total Row.fromDebtor rs = total Payment.debtor ps ∧
      ∀ i, paid rs i = min (room i) (offered ps i)) := by
  induction ps generalizing b room with
  | nil => simp [journal,total,left,paid,offered,byPayer]
  | cons p ps ih =>
    let r := record b room p
    let next := b - p.debtor - r.credit
    let limits := fun i => room i - if p.payer = i then r.credit else 0
    let tail := journal next limits ps
    obtain ⟨account,cash,cap,full⟩ := ih next limits
    change total Row.fromDebtor tail + total Row.credit tail + left next tail = next at account
    have facts : r.fromDebtor + r.credit + next = b ∧
        r.fromDebtor + r.credit + r.extra = p.debtor + p.cash ∧
        r.credit ≤ p.cash ∧ r.credit ≤ room p.payer ∧
        (0 < next → r.fromDebtor = p.debtor ∧ r.credit = min p.cash (room p.payer)) :=
      arithmetic b p.debtor p.cash (room p.payer)
    obtain ⟨step,book,mc,kc,nonzero⟩ := facts
    have rem : left b (r :: tail) = left next tail :=
      next_left b _ _ _ _ _ step
    rw [journal]
    change total Row.fromDebtor (r :: tail) + total Row.credit (r :: tail) + left b (r :: tail) = b ∧ _
    refine ⟨by rw [rem]; simp only [total]; omega,?_,?_,?_⟩
    · change total Row.fromDebtor (r :: tail) + total Row.credit (r :: tail) + total Row.extra (r :: tail) = _
      change total Row.fromDebtor tail + total Row.credit tail + total Row.extra tail = _ at cash
      simp only [total]
      omega
    · intro i
      have bound := cap i
      change paid (r :: tail) i ≤ _
      change paid tail i ≤ min (limits i) (offered ps i) at bound
      change (if p.payer = i then r.credit else 0) + paid tail i ≤
        min (room i) ((if p.payer = i then p.cash else 0) + offered ps i)
      dsimp only [limits] at bound
      by_cases eq : p.payer = i
      · subst i; simp only [if_pos rfl] at bound ⊢; exact add_bound _ _ _ _ _ mc kc bound
      · simpa [eq] using bound
    · intro pos
      change 0 < left b (r :: tail) at pos
      rw [rem] at pos
      obtain ⟨debt,all⟩ := full pos
      obtain ⟨d,c⟩ := nonzero (by omega)
      refine ⟨?_,?_⟩
      · change total Row.fromDebtor tail = _ at debt
        change r.fromDebtor + total Row.fromDebtor tail = p.debtor + total Payment.debtor ps
        omega
      · intro i
        have eq := all i
        change paid tail i = min (limits i) (offered ps i) at eq
        change (if p.payer = i then r.credit else 0) + paid tail i =
          min (room i) ((if p.payer = i then p.cash else 0) + offered ps i)
        dsimp only [limits] at eq
        by_cases hit : p.payer = i
        · subst i; simp only [if_pos rfl] at eq ⊢; rw [eq,c]; exact add_eq ..
        · simpa [hit] using eq
private theorem total_eq (f g : α → Nat) (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,h x (.head _),ih (fun y hy => h y (.tail _ hy))]

private theorem zero_total (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp_all [total]

theorem compare_grouped (key : α → I) (value : α → Nat) (xs ys : List α)
    (le : ∀ i, byPayer key value xs i ≤ byPayer key value ys i) :
    total value xs ≤ total value ys := by
  let sum := fun (f : I → Bool) (rs : List α) =>
    total (fun r => if f (key r) then value r else 0) rs
  have remove (f : I → Bool) (i : I) (rs : List α) :
      sum f rs = (if f i then byPayer key value rs i else 0) + sum (fun j => if j = i then false else f j) rs := by
    induction rs with
    | nil => simp [sum,byPayer,total]
    | cons r rs ih =>
      dsimp only [sum,byPayer] at ih ⊢
      simp only [total]
      by_cases e : key r = i <;> cases a : f i <;> simp [e,a] at ih ⊢ <;> omega
  have aux (ids : List I) (f : I → Bool)
      (covers : ∀ r ∈ xs, f (key r) = true → key r ∈ ids) :
      sum f xs ≤ sum f ys := by
    induction ids generalizing f with
    | nil =>
      have eq : sum f xs = 0 := by
        rw [← zero_total xs]
        apply total_eq
        intro r mem
        split
        · rename_i h; cases covers r mem h
        · rfl
      rw [eq]; exact Nat.zero_le _
    | cons i ids ih =>
      rw [remove f i xs,remove f i ys]
      apply Nat.add_le_add
      · cases f i <;> simp [le]
      · refine ih (fun j => if j = i then false else f j) ?_
        intro r mem active
        dsimp only at active
        split at active
        · contradiction
        · rename_i diff
          exact (List.mem_cons.mp (covers r mem active)).resolve_left diff
  have h := aux (xs.map key) (fun _ => true)
    (fun r mem _ => List.mem_map.mpr ⟨r,mem,rfl⟩)
  simpa [sum] using h

private theorem debtor_le (b : Nat) (room : I → Nat) (ps : List (Payment I)) :
    total Row.fromDebtor (journal b room ps) ≤ total Payment.debtor ps := by
  induction ps generalizing b room with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.add_le_add (Nat.min_le_right _ _) (ih _ _)

private theorem compare_left (b : Nat) (room : I → Nat) (ps qs : List (Payment I))
    (debt : total Payment.debtor ps = total Payment.debtor qs)
    (same : ∀ i, offered ps i = offered qs i) :
    left b (journal b room ps) ≤ left b (journal b room qs) := by
  by_cases pos : 0 < left b (journal b room ps)
  · obtain ⟨l,_,_,full⟩ := balanced b room ps
    obtain ⟨r,_,cap,_⟩ := balanced b room qs
    obtain ⟨deb,spent⟩ := full pos
    have comp := compare_grouped (fun r : Row I => r.payment.payer) Row.credit (journal b room qs) (journal b room ps)
      (fun i => by change paid (journal b room qs) i ≤ paid (journal b room ps) i; rw [spent,same]; exact cap i)
    have bound := debtor_le b room qs
    omega
  · omega

/-- Порядок и дробление не влияют на остаток перед кредитором при тех же
общих поступлениях от должника и по каждому поручительству. -/
theorem order_independent (b : Nat) (room : I → Nat) (ps qs : List (Payment I))
    (debt : total Payment.debtor ps = total Payment.debtor qs)
    (same : ∀ i, offered ps i = offered qs i) :
    left b (journal b room ps) = left b (journal b room qs) :=
  Nat.le_antisymm (compare_left b room ps qs debt same)
    (compare_left b room qs ps debt.symm fun i => (same i).symm)

theorem ordered (b : Nat) (room : I → Nat) (ps : List (Payment I)) (r : Row I)
    (mem : r ∈ journal b room ps) : r.question.afterDebtor ≤ r.question.beforeDebtor := by
  induction ps generalizing b room with
  | nil => cases mem
  | cons p ps ih =>
    rw [journal] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [record]; omega
    · exact ih _ _ tail

end Obligations.Audit.MultipleSureties
