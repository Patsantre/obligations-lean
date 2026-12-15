import Audit.BatchCash
import Audit.WireTransferParagraphs

namespace Obligations.Audit.BatchWires
open Consistency Composition PaymentAllocation WireConsistency WireTransferParagraphs
open BatchTimeline BatchPayments
open Surety (Moment)

/-- Один перевод с назначением на первый договор. В обеих ценах отдельно
учтён основной долг, без издержек и процентов. Комиссия платится сверх суммы. -/
structure Transfer (P : Type) where
  sales : Sales String P Unit
  prices : Position sales
  firstDuty : String
  secondDuty : String
  wire : BankPayment.Wire String String
  address : P → String
  amount : Nat
  fee : Nat

structure Register (P : Type) where
  operation : String → String
  lookup : String → Transfer P

variable {P : Type} (t : Transfer P) (reading : Reading) (cut : Nat)

def view : Assessment (History t.sales String String) Reading :=
  ⟨⟨⟨t.prices,{},{}⟩,t.wire,t.address,.first,t.amount⟩,⟨cut,24⟩,⟨cut,24⟩,reading⟩

def event (day : Nat) : Event P :=
  ⟨⟨day,24⟩,
    ⟨⟨t.sales.first.id,t.firstDuty,t.sales.buyer,t.sales.seller⟩,
      ⟨t.sales.second.id,t.secondDuty,t.sales.buyer,t.sales.seller⟩,
      t.sales.distinct,rfl,rfl,
      ⟨.dated t.sales.first.dueDay t.sales.second.dueDay,t.sales.first.security,t.sales.second.security,
        fun _ => false,.atPayment .first⟩,t.amount⟩⟩

def visible : Option Nat := do
  let some d ← legalDay t.wire reading | none
  if d ≤ cut then some d else none

theorem visible_iff (day : Nat) : visible t reading cut = some day ↔
    legalDay t.wire reading = some (some day) ∧ day ≤ cut := by
  cases h : legalDay t.wire reading with
  | none => simp [visible,h]
  | some d =>
    cases d with
    | none => simp [visible,h]
    | some n => by_cases v : n ≤ cut <;> simp [visible,h,v] <;> intro e <;> subst day <;> simp_all

theorem bank_witness : Witness bank (view t reading cut) (bankResult (view t reading cut)) :=
  (bank_result_exact _ (by simp [view,Moment.before]) _).mpr rfl

theorem gap : (bank (s := t.sales)).gap (view t reading cut) .date ↔
    legalDay t.wire reading = none := Iff.rfl

def unique : List String → List String
  | [] => []
  | k :: ks => k :: (unique ks).filter (· != k)

theorem member (ks : List String) (id : String) : id ∈ unique ks ↔ id ∈ ks := by
  induction ks with
  | nil => simp [unique]
  | cons k ks ih =>
    by_cases h : id = k <;> simp [unique,ih,h,List.mem_filter]

theorem filters (xs : List String) (f g : String → Bool) :
    (xs.filter f).filter g = xs.filter (fun k => f k && g k) := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases a : f h <;> cases b : g h <;> simp [List.filter,a,b,ih]

def occurrences (id : String) (xs : List String) := (xs.filter (· == id)).length

theorem once (ks : List String) (id : String) :
    occurrences id (unique ks) = if id ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp [unique,occurrences]
  | cons k ks ih =>
    by_cases eq : k = id
    · subst k
      have empty : ((unique ks).filter (· != id)).filter (· == id) = [] := by
        rw [filters]
        have e : (fun k : String => (k != id) && (k == id)) = fun _ => false := by
          funext x
          cases h : x == id <;> simp [bne,h]
        rw [e]
        generalize unique ks = l
        induction l <;> simp_all [List.filter]
      simp [unique,occurrences,empty]
    · have keep : ((unique ks).filter (· != k)).filter (· == id) = (unique ks).filter (· == id) := by
        rw [filters]
        congr 1
        funext x
        by_cases h : x = id <;> simp [h,eq,Ne.symm eq]
      unfold occurrences at *
      simp [unique,List.filter,(beq_eq_false_iff_ne _ _).mpr eq,keep,ih,Ne.symm eq]

variable (reg : Register P) (docs : List String)

def ids := unique (docs.map reg.operation)
def collect : List String → List (String × Nat)
  | [] => []
  | k :: ks => match visible (reg.lookup k) reading cut with
    | none => collect ks
    | some d => (k,d) :: collect ks

def rows := collect reading cut reg (ids reg docs)
def events := (rows reading cut reg docs).map fun z => event (reg.lookup z.1) z.2
def complete := ∀ k ∈ ids reg docs, legalDay (reg.lookup k).wire reading ≠ none

theorem rows_iff (k : String) (day : Nat) :
    (k,day) ∈ rows reading cut reg docs ↔
      (∃ doc ∈ docs, reg.operation doc = k) ∧
      legalDay (reg.lookup k).wire reading = some (some day) ∧ day ≤ cut := by
  rw [← visible_iff,← List.mem_map,← member]
  unfold rows ids
  generalize unique (docs.map reg.operation) = ks
  induction ks with
  | nil => simp [collect]
  | cons h tl ih =>
    cases a : visible (reg.lookup h) reading cut <;> by_cases eq : k = h <;>
      simp [collect,a,eq,ih]
    all_goals subst h <;> simp [ih,a]
    exact ⟨fun h => h.elim Eq.symm And.right,fun h => .inl h.symm⟩
theorem count (ks : List String) (id : String) :
    occurrences id ((collect reading cut reg ks).map Prod.fst) =
      if (visible (reg.lookup id) reading cut).isSome then occurrences id ks else 0 := by
  induction ks with
  | nil => simp [collect,occurrences]
  | cons h tl ih =>
    unfold occurrences at *
    by_cases eq : h = id
    · subst h
      cases a : visible (reg.lookup id) reading cut <;> simp [collect,a,List.filter,ih]
    · cases a : visible (reg.lookup h) reading cut <;>
        simp [collect,a,List.filter,(beq_eq_false_iff_ne _ _).mpr eq,ih]

theorem posted_once (id : String) :
    occurrences id ((rows reading cut reg docs).map Prod.fst) =
      if (visible (reg.lookup id) reading cut).isSome then
        if id ∈ docs.map reg.operation then 1 else 0
      else 0 := by rw [rows,count,ids,once]

end Obligations.Audit.BatchWires
