import Obligations.PluralObligation
import Obligations.UnilateralExercise
import Obligations.DatedDuty

/-! Сарбаш, гл. 2, § 23, с. 101–104. Один должник, солидарные кредиторы.
Требования предъявляются на весь непогашенный остаток. -/

namespace Obligations.SolidaryCreditors
open PluralObligation

variable {n face : Nat} {Party Act : Type}
abbrev External (n face : Nat) := Account (Exposure.solidaryCreditors (n := n) (face := face))

/-- Общая дата наступления обязанности и действующие индивидуальные отсрочки.
Для каждой отсрочки известен круг кредиторов, к которым она применима. -/
structure Terms (n : Nat) where
  dueDay : Nat
  deferredUntil : Fin n → Nat := fun _ => 0

def Terms.dueFor (t : Terms n) (i : Fin n) (day : Nat) : Bool :=
  decide (max t.dueDay (t.deferredUntil i) ≤ day)

def moneyClaim (a : External n face) (p : Parties Party n) (pay : Nat → Act)
    (t : Terms n) (i : Fin n) (day : Nat) : Option (Obligation Party Act) :=
  if t.dueFor i day then a.claim p pay i else none

structure Demand (n : Nat) where
  claimant : Fin n
  delivery : UnilateralExercise.Delivery
  otherwiseEffective : Bool := true

inductive Direction (n : Nat) where
  | free
  | one (claimant : Fin n)
  | competing
  deriving DecidableEq

private def Direction.add (s : Direction n) (i : Fin n) : Direction n :=
  match s with
  | .free => .one i
  | .one j => if i = j then s else .competing
  | .competing => .competing

def Demand.effectiveBy (d : Demand n) (t : Terms n) (day : Nat) : Bool :=
  match d.delivery.day with
  | some delivered => delivered ≤ day && t.dueFor d.claimant delivered && d.otherwiseEffective
  | none => false

/-- Действующие требования на момент передачи. Для событий в один день в
список включены только уже предъявленные к этому моменту требования.
Преждевременное требование в этих казусах нужно предъявить заново. -/
def direction (t : Terms n) (notices : List (Demand n)) (day : Nat) : Direction n :=
  notices.foldl (fun s d => if d.effectiveBy t day then s.add d.claimant else s) .free

/-- Все и только действующие заявители, с учётом отсрочки именно этого лица. -/
def Direction.represents (route : Direction n) (seen : Fin n → Prop) : Prop :=
  match route with
  | .free => ∀ i, ¬ seen i
  | .one j => ∀ i, seen i ↔ i = j
  | .competing => ∃ i j, seen i ∧ seen j ∧ i ≠ j

private theorem represents_add (r : Direction n) (seen : Fin n → Prop) (i : Fin n)
    (prior : r.represents seen) : (r.add i).represents (fun j => seen j ∨ i = j) := by
  cases r with
  | free => intro j; simp [prior j,eq_comm]
  | one k =>
    by_cases same : i = k
    · subst k
      simp only [Direction.add,if_pos rfl]
      intro j
      change (seen j ∨ i = j) ↔ j = i
      rw [prior j]
      exact ⟨fun h => h.elim id Eq.symm,Or.inl⟩
    · simp only [Direction.add,if_neg same]
      exact ⟨i,k,Or.inr rfl,Or.inl ((prior k).mpr rfl),same⟩
  | competing =>
    obtain ⟨a,b,ha,hb,distinct⟩ := prior
    exact ⟨a,b,Or.inl ha,Or.inl hb,distinct⟩

theorem direction_represents (t : Terms n) (notices : List (Demand n)) (day : Nat) :
    (direction t notices day).represents
      (fun i => ∃ d ∈ notices, d.effectiveBy t day = true ∧ d.claimant = i) := by
  have run (ds : List (Demand n)) (r : Direction n) (seen : Fin n → Prop) (ok : r.represents seen) :
      (ds.foldl (fun s d => if d.effectiveBy t day then s.add d.claimant else s) r).represents
        (fun i => seen i ∨ ∃ d ∈ ds, d.effectiveBy t day = true ∧ d.claimant = i) := by
    induction ds generalizing r seen with
    | nil => simpa using ok
    | cons d ds ih =>
      by_cases yes : d.effectiveBy t day = true
      · have next := ih _ _ (represents_add r seen d.claimant ok)
        simpa [List.foldl,yes,List.mem_cons,or_and_right,exists_or,or_assoc] using next
      · simpa [List.foldl,yes,List.mem_cons,or_and_right,exists_or] using ih r seen ok
  simpa [direction] using run notices .free (fun _ => False) (fun _ => id)

inductive ReceiptIssue where
  | anotherClaimant | competingDemands | unauthorized
  deriving DecidableEq

/-- Право получить исполнение для данного кредитора и полномочия фактически
принимающего лица проверяются отдельно. Прочие условия исполнения соблюдены. -/
def checkRecipient [DecidableEq Party] (p : Parties Party n) (route : Direction n)
    (forWhom : Fin n) (actual : Party) (authority : ProperRecipient.Authority) :
    Except ReceiptIssue Unit := do
  match route with
  | .free => pure ()
  | .one j => if j ≠ forWhom then throw .anotherClaimant
  | .competing => throw .competingDemands
  if actual ≠ p.member forWhom && !authority.bindsCreditor then throw .unauthorized

structure Receipt (n : Nat) where
  receiver : Fin n
  credited : Nat

structure Payment (n face : Nat) where
  account : External n face
  receipt : Receipt n
  excess : Nat

def receive [DecidableEq Party] (a : External n face) (p : Parties Party n)
    (t : Terms n) (notices : List (Demand n)) (day : Nat) (forWhom : Fin n) (actual : Party)
    (authority : ProperRecipient.Authority) (amount : Nat) : Except ReceiptIssue (Payment n face) := do
  checkRecipient p (direction t notices day) forWhom actual authority
  let credited := a.creditable forWhom amount
  return ⟨a.post forWhom amount, ⟨forWhom, credited⟩, amount - credited⟩

theorem receiptClosesAll (a : External n face) (i j : Fin n) (cash : Nat)
    (enough : a.remaining ≤ cash) : (a.post i cash).claimAmount j = 0 := by
  have h := a.conserved i cash
  have applied : a.creditable i cash = a.remaining := by
    simp [Account.creditable, Account.claimAmount, Nat.min_eq_right enough]
  change (a.post i cash).remaining = 0
  omega

/-- Развёрстка конкретного поступления. Разрешённая разбивка охватывает
ровно зачтённую сумму. Получатель сразу удерживает свою долю. -/
structure Distribution (r : Receipt n) where
  private mk ::
  shares : Division n r.credited
  book : Account (.severalCreditors shares)

def distribute (r : Receipt n) (shares : Division n r.credited) : Distribution r :=
  ⟨shares, (Account.start (.severalCreditors shares)).post r.receiver (shares.amount r.receiver)⟩

def Distribution.claim {r : Receipt n} (s : Distribution r) (p : Parties Party n)
    (pay : Nat → Act) (i : Fin n) : Option (Obligation Party Act) :=
  Money.paymentDuty (p.member r.receiver) (p.member i) pay (s.book.claimAmount i)

def Distribution.forward {r : Receipt n} (s : Distribution r) (i : Fin n) (cash : Nat) :
    Distribution r := {s with book := s.book.post i cash}

/-- Одна неделимая вещь для нескольких покупателей. Для каждого требования
берём одну общую историю передачи этой вещи. -/
def itemDuty (p : Parties Party n) (content : Content Act) (t : Terms n) (i : Fin n)
    (history : PerformanceHistory) : DatedDuty Party Act :=
  ⟨⟨p.opposite, p.member i, content⟩, max t.dueDay (t.deferredUntil i), history⟩

def deliverItem [DecidableEq Party] (history : PerformanceHistory) (p : Parties Party n)
    (t : Terms n) (notices : List (Demand n)) (day : Nat) (forWhom : Fin n) (actual : Party)
    (authority : ProperRecipient.Authority) : Except ReceiptIssue PerformanceHistory := do
  match history with
  | .fulfilled _ => return history
  | .pending =>
      checkRecipient p (direction t notices day) forWhom actual authority
      return .fulfilled ⟨day, true⟩

end Obligations.SolidaryCreditors
