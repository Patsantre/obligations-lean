import Audit.EstateBook
import Audit.PaymentDirectionConsistency

namespace Obligations.Audit.EstatePaymentDirection
open ClaimTransfer SoleHeirIdentity PaymentAllocation PaymentDirectionConsistency

/-- Расчётная реконструкция для двух однородных долгов одному кредитору.
Квитанция сообщает валовую сумму, наследственный журнал — зачисленную. -/
inductive Posting (receipts : String → Option (Facts × Nat)) :
    Amounts → List (Entry String (P × Nat)) → Amounts → Prop
  | nil (b) : Posting receipts b [] b
  | cons {b row tail left f cash} (d : Distribution b cash)
      (receipt : receipts row.id = some (f,cash))
      (settled : f.post row.time.day b cash = .ok d)
      (credited : d.shares.total = row.event.2)
      (next : Posting receipts
        ⟨b.first - d.shares.first,b.second - d.shares.second⟩ tail left) :
      Posting receipts b (row :: tail) left

inductive Issue where
  | estate (reason : Death.Issue)
  | missingReceipt (id : String)
  | allocation (id : String) (reason : Unresolved)
  | amountMismatch (id : String)

def replay (receipts : String → Option (Facts × Nat)) (b : Amounts) :
    List (Entry String (P × Nat)) → Except Issue Amounts
  | [] => .ok b
  | row :: tail => do
    let some (f,cash) := receipts row.id | throw (.missingReceipt row.id)
    let d ← (f.post row.time.day b cash).mapError (.allocation row.id)
    if d.shares.total ≠ row.event.2 then throw (.amountMismatch row.id)
    replay receipts ⟨b.first - d.shares.first,b.second - d.shares.second⟩ tail

theorem replay_exact {rows : List (Entry String (P × Nat))} :
    replay receipts b rows = .ok left ↔ Posting receipts b rows left := by
  constructor
  · induction rows generalizing b with
    | nil => intro h; cases h; exact .nil _
    | cons row tail ih =>
      intro ok
      cases h : receipts row.id with
      | none => simp [replay,h,throw,MonadExceptOf.throw] at ok
      | some pair =>
        obtain ⟨f,cash⟩ := pair
        cases run : f.post row.time.day b cash with
        | error e => simp [replay,h,run,Except.mapError,bind,Except.bind] at ok
        | ok d =>
          simp only [replay,h,run,Except.mapError,bind,Except.bind] at ok
          split at ok
          · contradiction
          · exact .cons d h run (by simp_all) (ih ok)
  · intro trace
    induction trace with
    | nil => rfl
    | cons d receipt settled credited _ ih =>
      simpa [replay,receipt,settled,credited,Except.mapError,bind,Except.bind] using ih

theorem conserved {rows : List (Entry String (P × Nat))}
    (h : Posting receipts b rows left) (start : Nat) :
    left.total + rows.foldl (fun n row => n + row.event.2) start = b.total + start := by
  induction h generalizing start with
  | nil => rfl
  | cons d _ _ credited _ ih =>
    simp only [List.foldl]
    rw [ih]
    have first := d.withinFirst
    have second := d.withinSecond
    simp only [Amounts.total] at credited ⊢
    omega

theorem estate_conserved [DecidableEq P] (c : EstateBook.Case 2 P Item) (cut known)
    (budget : EstateBudget) (b left : Amounts)
    (sameCreditor : (c.other 0).key.creditor = (c.other 1).key.creditor)
    (first : c.death.opening (c.other 0) .debtor c.book cut known = .ok b.first)
    (second : c.death.opening (c.other 1) .debtor c.book cut known = .ok b.second)
    (read : estateBudget c.death c.main c.book c.estate cut known = .ok budget)
    (rowsRead : estateRows c.death c.main.key.creditor c.estate cut = .ok rows)
    (posted : Posting receipts b rows left) :
    ∃ creditor x y, (c.other 0).key.creditor = creditor ∧ (c.other 1).key.creditor = creditor ∧
      c.death.opening (c.other 0) .debtor c.book cut known = .ok x ∧
      c.death.opening (c.other 1) .debtor c.book cut known = .ok y ∧
      left.total + budget.alreadyUsed = x + y := by
  have used := (budget_facts _ _ _ _ _ _ _ read).2.1
  simp [otherUsed,rowsRead,Except.map] at used
  refine ⟨_,_,_,rfl,sameCreditor.symm,first,second,?_⟩
  rw [← used]
  simpa [Amounts.total] using conserved posted 0

open Consistency

structure Ledger (P : Type) where
  budget : EstateBudget
  opening : Amounts
  rows : List (Entry String (P × Nat))

def ledger [DecidableEq P] (c : EstateBook.Case 2 P Item) (cut known : Surety.Moment) :
    Except Death.Issue (Ledger P) := do
  if ¬ EstateBook.allInBook c then throw .scope
  if (c.other 0).key.creditor ≠ (c.other 1).key.creditor then throw .scope
  let budget ← estateBudget c.death c.main c.book c.estate cut known
  if budget.value < budget.alreadyUsed then throw (.debt .capacity)
  let x ← c.death.opening (c.other 0) .debtor c.book cut known
  let y ← c.death.opening (c.other 1) .debtor c.book cut known
  let rows ← estateRows c.death c.main.key.creditor c.estate cut
  return ⟨budget,⟨x,y⟩,rows⟩

private theorem ledger_budget [DecidableEq P] (c : EstateBook.Case 2 P Item) (cut known)
    (l : Ledger P) (ok : ledger c cut known = .ok l) :
    estateBudget c.death c.main c.book c.estate cut known = .ok l.budget ∧
    l.budget.alreadyUsed ≤ l.budget.value := by
  unfold ledger at ok
  by_cases scope : EstateBook.allInBook c <;> simp [scope,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at ok
  by_cases same : (c.other 0).key.creditor = (c.other 1).key.creditor <;>
    simp [same,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at ok
  cases h : estateBudget c.death c.main c.book c.estate cut known <;>
    simp [h,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  split at ok <;> try contradiction
  cases x : c.death.opening (c.other 0) .debtor c.book cut known <;> simp [x] at ok
  cases y : c.death.opening (c.other 1) .debtor c.book cut known <;> simp [y] at ok
  cases rows : estateRows c.death c.main.key.creditor c.estate cut <;> simp [rows] at ok
  subst l
  exact ⟨rfl,by dsimp; omega⟩

def assessment (c : EstateBook.Case 2 P Item) (cut known : Surety.Moment) (reading : R)
    (left : Amounts) : Assessment (EstateRules.File 2 P Item) R :=
  ⟨⟨c.death,c.main,c.book,c.estate,fun _ _ i => if i = 0 then left.first else left.second⟩,
    cut,known,reading⟩

def check [DecidableEq P] (c : EstateBook.Case 2 P Item) (cut known : Surety.Moment) (reading : R)
    (receipts : String → Option (Facts × Nat)) (rules : EstateRules.Rules 2 P Item R Rule) : Except Issue Bool := do
  let l ← (ledger c cut known).mapError .estate
  let left ← replay receipts l.opening l.rows
  (EstateRules.check rules (assessment c cut known reading left)).mapError .estate

theorem check_exact [DecidableEq P] (c : EstateBook.Case 2 P Item) (cut known : Surety.Moment) (reading : R)
    (receipts : String → Option (Facts × Nat)) (rules : EstateRules.Rules 2 P Item R Rule) (gap) :
    check c cut known reading receipts rules = .ok true ↔
      ∃ l left amounts, ledger c cut known = .ok l ∧ Posting receipts l.opening l.rows left ∧
        Composition.Witness (EstateRules.model rules gap) (assessment c cut known reading left) amounts := by
  unfold check
  cases ledger c cut known with
  | error e => simp [Except.mapError,bind,Except.bind]
  | ok l =>
    simp only [Except.mapError,bind,Except.bind,Except.ok.injEq,exists_eq_left']
    simp only [exists_and_left,exists_eq_left',← replay_exact]
    cases replay receipts l.opening l.rows with
    | error e => simp
    | ok left =>
      simp only [Except.ok.injEq]
      constructor
      · intro test
        have valid : EstateRules.check rules (assessment c cut known reading left) = .ok true := by
          cases v : EstateRules.check rules (assessment c cut known reading left) <;>
            simp_all [Except.mapError]
        obtain ⟨a,w⟩ := (EstateRules.check_iff_witness rules gap _).mp valid
        exact ⟨left,rfl,a,w⟩
      · rintro ⟨_,rfl,a,w⟩
        rw [(EstateRules.check_iff_witness rules gap _).mpr ⟨a,w⟩]

theorem budget_joint [DecidableEq P] (c : EstateBook.Case 2 P Item) (cut known)
    (receipts) (gap) (l : Ledger P) (left : Amounts) (ok : ledger c cut known = .ok l)
    (run : replay receipts l.opening l.rows = .ok left) :
    ∃ amounts, Posting receipts l.opening l.rows left ∧
      Composition.Witness (EstateRules.model EstateRules.budgetRules gap)
        (assessment c cut known () left) amounts := by
  obtain ⟨budget,within⟩ := ledger_budget _ _ _ _ ok
  obtain ⟨a,w⟩ := EstateRules.budget_rules_joint gap (assessment c cut known () left)
    ⟨l.budget,budget,within⟩
  exact ⟨a,replay_exact.mp run,w⟩

private def equalPriority : Facts :=
  ⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,.absent⟩
private def entry (amount : Nat) : Entry String (Unit × Nat) :=
  ⟨"estate","receipt",⟨6,0⟩,((),amount)⟩

example : replay (fun _ => some (equalPriority,30)) ⟨40,20⟩ [entry 30] = .ok ⟨20,10⟩ := rfl
example : replay (fun _ => some (equalPriority,70)) ⟨40,20⟩ [entry 60] = .ok ⟨0,0⟩ := rfl
example : replay (fun _ => some (equalPriority,70)) ⟨40,20⟩ [entry 70] =
    .error (.amountMismatch "receipt") := rfl

/-- Две записи одной квитанции в деле сводятся к одной операции.
До неё критерий проверяется и при отсутствии сведений о назначении. -/
theorem dated_joint_examples :
    let read := fun cap day receipts =>
      check (EstateBook.twoBankDebts cap 0) ⟨day,0⟩ ⟨17,0⟩ () receipts EstateRules.budgetRules
    let chronological := {equalPriority with timing := .dated 5 4}
    read 100 15 (fun _ => none) = .ok true ∧
    read 100 16 (fun _ => some (chronological,20)) = .ok true ∧
    read 100 16 (fun _ => some (equalPriority,20)) =
      .error (.allocation "платёж банку" .fractionalUnit) ∧
    read 10 16 (fun _ => some (chronological,20)) =
      .error (.estate (.debt .capacity)) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- При равной очередности платёж 21 уменьшает остатки 40 и 30 на 12 и 9.
Дополнительное требование выделить первому долгу 29 превышает его остаток. -/
theorem split_joint_example :
    let base := EstateBook.twoBankDebts 100 0
    let rows := base.estate.otherEstatePayments.map (fun r => {r with event := (r.event.1,21)})
    let c := {base with estate := {base.estate with otherEstatePayments := rows}}
    let read := check c ⟨16,0⟩ ⟨17,0⟩ () (fun _ => some (equalPriority,21))
    read EstateRules.budgetRules = .ok true ∧
      read (fun a => ⟨.unpaidDebt,1,⟨29,29⟩⟩ :: EstateRules.budgetRules a) = .ok false := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.EstatePaymentDirection
