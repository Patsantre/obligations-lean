import Audit.IndividualThingConsistency
import Audit.WireEpisode

namespace Obligations.Audit.WireBook
open PaymentAllocation PaymentComponents DesignatedPayment BankPayment WireConsistency

private theorem next (a b x : Nat) : a - x + (b - (x - a)) = a + b - x := by omega

/-- Очередность и состав долга сохраняются между переводами. -/
theorem split (debt : Debt) (a b : Nat) (order : Priority) :
    ((debt.settle a order).remaining.settle b order).remaining =
      (debt.settle (a+b) order).remaining := by
  obtain ⟨i,j,k,hij,hjk,hik⟩ := order
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals simp only [Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount,Nat.sub_sub,next]

structure Entry (K B L : Type) where
  id : K
  side : Side
  wire : Wire B L
  amount : Nat
  fee : Nat

structure Book (s : Sales K P I) (B L : Type) where
  opening : Accounts s
  address : P → L
  reading : Reading
  ruble : K
  duty : Side → K
  rows : List (Entry K B L)

variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (b : Book s B L) (cut : Nat)

def payment (a : Accounts s) (x : Entry K B L) : WireEpisode.Payment s B L :=
  ⟨⟨a,x.wire,b.address,x.side,x.amount⟩,b.duty x.side,b.ruble,x.id,x.fee,b.reading⟩

def contribution (x : Entry K B L) (i : Side) :=
  if x.side = i then
    match legalDay x.wire b.reading with
    | some (some t) => if t ≤ cut then x.amount else 0
    | _ => 0
  else 0

def paid (i : Side) : List (Entry K B L) → Nat
  | [] => 0
  | x :: xs => contribution b cut x i + paid i xs

def closing (i : Side) :=
  ((b.opening.debt i).settle (paid b cut i b.rows) (b.opening.charges i).priority).remaining

def Step (a : Accounts s) (x : Entry K B L) (z : Accounts s) :=
  ∃ day o, WireEpisode.reports (payment b a x) day cut o ∧
    x.wire.accountsAsOf a (s.contract x.side).id x.amount cut = .ok z ∧
    ∀ i, (z.charges i).priority = (a.charges i).priority

def Trace : Accounts s → List (Entry K B L) → Accounts s → Prop
  | a,[],z => z = a
  | a,x :: xs,z => ∃ mid, Step b cut a x mid ∧ Trace mid xs z

private theorem priorities (a : Accounts s) (x : Entry K B L) (z : Accounts s)
    (run : x.wire.accountsAsOf a (s.contract x.side).id x.amount cut = .ok z) :
    ∀ i, (z.charges i).priority = (a.charges i).priority := by
  have identified : s.lookup (s.contract x.side).id = some x.side := by
    cases x.side
    · exact (lookupContractIds s).1
    · exact (lookupContractIds s).2
  unfold Wire.accountsAsOf at run
  split at run
  · split at run
    · simp only [Accounts.payById,identified,Option.elim,bind,Except.bind,pure,Except.pure] at run
      generalize h : a.prices.post _ _ _ = e at run
      cases e with
      | error => contradiction
      | ok r =>
        obtain ⟨id,side,wire,amount,fee⟩ := x
        cases side <;> cases run <;> intro i <;> cases i <;> rfl
    · cases run; intro i; rfl
  · cases run; intro i; rfl

theorem step_iff (a : Accounts s) (x : Entry K B L) :
    (∃ z, Step b cut a x z) ↔ legalDay x.wire b.reading ≠ none := by
  constructor
  · rintro ⟨z,day,o,w,_⟩
    have eq : legalDay x.wire b.reading = some day :=
      (WireEpisode.reports_exact (payment b a x) day cut).mp ⟨o,w⟩
    simp [eq]
  · intro known
    cases date : legalDay x.wire b.reading with
    | none => contradiction
    | some day =>
      obtain ⟨o,w⟩ := (WireEpisode.reports_exact (payment b a x) day cut).mpr date
      have actual := WireEpisode.actual _ _ _ _ w
      dsimp only [payment] at actual
      cases run : x.wire.accountsAsOf a (s.contract x.side).id x.amount cut with
      | error e => rw [run] at actual; contradiction
      | ok z => exact ⟨z,day,o,w,run,priorities _ _ _ _ run⟩

private theorem zero (d : Debt) (order : Priority) : (d.settle 0 order).remaining = d := by
    obtain ⟨j,k,l,valid⟩ := order
    cases j <;> cases k <;> cases l <;>
      simp [Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount]

theorem step_result (a : Accounts s) (x : Entry K B L) (z : Accounts s)
    (ok : Step b cut a x z) (i : Side) :
    z.debt i = ((a.debt i).settle (contribution b cut x i) (a.charges i).priority).remaining ∧
    (z.charges i).priority = (a.charges i).priority := by
  obtain ⟨day,o,w,run,same⟩ := ok
  have date : legalDay x.wire b.reading = some day :=
    (WireEpisode.reports_exact (payment b a x) day cut).mp ⟨o,w⟩
  have actual := WireEpisode.actual _ _ _ _ w
  dsimp only [payment] at actual
  rw [run] at actual
  have eq := Except.ok.inj actual
  refine ⟨?_,same i⟩
  by_cases side : x.side = i
  · subst i
    have first := congrArg Prod.fst eq
    cases day with
    | none => simpa [contribution,date,zero,balances] using first
    | some t =>
      by_cases visible : t ≤ cut <;> simpa [contribution,date,visible,zero,balances] using first
  · have otherSide : other x.side = i := by cases h : x.side <;> cases i <;> simp_all [other]
    have second : z.debt (other x.side) = a.debt (other x.side) := congrArg Prod.snd eq
    rw [otherSide] at second
    simpa [contribution,side,zero] using second

theorem trace_iff (a : Accounts s) (xs : List (Entry K B L)) :
    (∃ z, Trace b cut a xs z) ↔ ∀ x ∈ xs, legalDay x.wire b.reading ≠ none := by
  induction xs generalizing a with
  | nil => simp [Trace]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← step_iff b cut a]
    constructor
    · rintro ⟨z,m,one,rest⟩
      exact ⟨⟨m,one⟩,(ih m).mp ⟨z,rest⟩⟩
    · rintro ⟨⟨m,one⟩,ok⟩
      obtain ⟨z,rest⟩ := (ih m).mpr ok
      exact ⟨z,m,one,rest⟩

theorem trace_result (a : Accounts s) (xs : List (Entry K B L)) (z : Accounts s)
    (ok : Trace b cut a xs z) (i : Side) :
    z.debt i = ((a.debt i).settle (paid b cut i xs) (a.charges i).priority).remaining := by
  induction xs generalizing a with
  | nil => cases show z = a from ok; simp [paid,zero]
  | cons x xs ih =>
    obtain ⟨m,one,rest⟩ := ok
    have result := step_result _ _ _ _ _ one i
    rw [ih m rest,result.1,result.2,split,paid]

def Ledger (book : Nat → Accounts s) :=
  ∀ n, Trace b n b.opening b.rows (book n)

theorem ledger_iff :
    (∃ book, Ledger b book) ↔ ∀ x ∈ b.rows, legalDay x.wire b.reading ≠ none := by
  constructor
  · rintro ⟨book,w⟩
    exact (trace_iff b 0 ..).mp ⟨_,w 0⟩
  · intro known
    exact Classical.axiomOfChoice fun n => (trace_iff b n ..).mpr known

theorem exact_balance (book : Nat → Accounts s) (ok : Ledger b book) (i : Side) :
    (book cut).debt i = closing b cut i :=
  trace_result _ _ _ _ _ (ok cut) i

theorem conserved (book : Nat → Accounts s) (ok : Ledger b book) (i : Side) :
    let opening := (b.opening.debt i).total
    let received := paid b cut i b.rows
    ((book cut).debt i).total + received = opening + (received - opening) := by
  rw [exact_balance _ _ _ ok]
  have eq := settlementConserves (b.opening.debt i) (paid b cut i b.rows) (b.opening.charges i).priority
  rw [(lastInLine ..).2] at eq
  exact eq

theorem reordered (i : Side) (xs ys : List (Entry K B L))
    (h : IndividualThingConsistency.Reordering xs ys) :
    paid b cut i xs = paid b cut i ys := by
  induction h with
  | refl => rfl
  | cons _ _ ih => simp only [paid,ih]
  | swap => simp only [paid]; omega
  | trans _ _ left right => exact left.trans right

theorem monotone (i : Side) (xs : List (Entry K B L)) (later : Nat) (le : cut ≤ later) :
    paid b cut i xs ≤ paid b later i xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    apply Nat.add_le_add _ ih
    unfold contribution
    split
    · cases legalDay x.wire b.reading with
      | none => exact Nat.le_refl _
      | some day => cases day <;> simp <;> split <;> split <;> omega
    · exact Nat.le_refl _

theorem shrinking (book : Nat → Accounts s) (ok : Ledger b book) (i : Side)
    (later : Nat) (le : cut ≤ later) :
    ((book later).debt i).principal ≤ ((book cut).debt i).principal := by
  have bound := monotone b cut i b.rows later le
  rw [exact_balance _ _ _ ok,exact_balance _ _ _ ok]
  unfold closing
  conv => lhs; rw [← Nat.add_sub_of_le bound,← split]
  exact remainingPrincipalBound ..

end Obligations.Audit.WireBook
