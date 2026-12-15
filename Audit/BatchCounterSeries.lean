import Audit.BatchCounterOrder

namespace Obligations.Audit.BatchCounterSeries
open Consistency Composition BatchPayments BatchMixedPayments BatchHandovers
open BatchSetoffTrace BatchCounterBands BatchCounterOrder
open BatchSetoffSeries (File Filing Case face paymentsTo)
variable {I P Q R : Type} [DecidableEq P]

structure Directory (P : Type) where
  claim : Debt P → Setoff.Claim P
  basis : Debt P → AssignedSetoff.Basis P

structure Instruction (P : Type) where
  counter : Debt P
  filing : Filing

abbrev Records (P : Type) := List (Discharge.Record String P)

def volume (k : Debt P) (id : String) (r : Discharge.Record String P) :=
  r.target == k && r.ground == .setoff id

def carry (h : Instruction P) (z : AssignedSetoff.Result P) :=
  z.ledger.book.records.filter (volume h.counter h.filing.id)

def posting (h : Instruction P) (z : AssignedSetoff.Result P) : Posting P :=
  ⟨h.counter,BatchSetoffSeries.block h.filing z⟩

variable (f : File P Q R) (dir : Directory P)

def nominal (k : Debt P) :=
  ((f.template.other.findDuty k).toOption.map (fun d => d.case.schedule.units)).getD 0

/-- Предыдущие записи именно по встречным требованиям сохраняются.
Для общей пассивной доли учитываем все зачёты и прямые платежи. -/
def request (past : Records P) (used : Nat) (h : Instruction P) :=
  let q := BatchSetoffSeries.request f used h.filing
  {q with
    other := {q.other with records := past ++ q.other.records}
    basis := dir.basis h.counter
    notice := {q.notice with active := dir.claim h.counter}}

def facts (past : Records P) (used : Nat) (h : Instruction P) :=
  BatchAssigned.facts f.plan f.docs f.source f.ids f.receipt f.cash
    (request f dir past used h) f.reading

noncomputable def assess (past : Records P) (used : Nat) (h : Instruction P) :=
  let a := facts f dir past used h
  AssignedSetoff.assessOn a.history.price a.history.other a.history.basis a.history.notice
    a.reading.1 a.history.awareness a.reading.2

noncomputable def replay : Records P → Nat → List (Instruction P) → Option (List (Posting P))
  | _,_,[] => some []
  | past,used,h::hs => do
    let .ok (some z) := assess f dir past used h | none
    let v := posting h z
    let tail ← replay (carry h z ++ past) (used + v.row.amount) hs
    return v :: tail

variable (a : Case P)

def good (past : Records P) (used : Nat) (h : Instruction P) :=
  (dir.claim h.counter).target = h.counter ∧ (dir.claim h.counter).extent = .whole ∧
  (dir.basis h.counter).counter = h.counter ∧
  (∀ r ∈ f.template.other.records, r.ground ≠ .setoff h.filing.id) ∧
  BatchAssigned.scope f.plan f.docs f.source f.ids f.receipt f.cash
    (request f dir past used h) f.reading a

def follows : Records P → Nat → List (Instruction P) → List (Posting P) → Prop
  | _,_,[],[] => True
  | past,used,h::hs,v::vs =>
    good f dir a past used h ∧ ∃ z, AssignedBar.produced (facts f dir past used h) z ∧
      v = posting h z ∧ follows (carry h z ++ past) (used + v.row.amount) hs vs
  | _,_,_,_ => False

def acceptable (vs : List (Posting P)) :=
  checked (paymentsTo f) (face f) (face f) 0 0 (blocks 0 vs) ∧
  ∀ k ∈ vs.map Posting.target, check (nominal f k) (slices k vs) = true

def domain (hs : List (Instruction P)) :=
  f.template.notice.passive.extent = .whole ∧ hs ≠ [] ∧
  ∃ vs, follows f dir a [] 0 hs vs ∧ acceptable f vs

theorem computed (past : Records P) (used : Nat) (hs : List (Instruction P)) (vs : List (Posting P))
    (ok : follows f dir a past used hs vs) : replay f dir past used hs = some vs := by
  induction hs generalizing past used vs with
  | nil => cases vs with
    | nil => rfl
    | cons => contradiction
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨_,z,run,eq,rest⟩ := ok
      subst v
      change assess f dir past used h = .ok (some z) at run
      have tail := ih _ _ _ rest
      rw [replay,run]
      simp only [tail,bind,Option.bind,pure]

end Obligations.Audit.BatchCounterSeries
