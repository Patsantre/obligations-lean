import Audit.BatchSetoffTrace

namespace Obligations.Audit.BatchSetoffSeries
open Consistency Composition BatchPayments BatchMixedPayments BatchHandovers BatchAssigned
open BatchSetoffTrace BatchSetoffBands
open WireConsistency (Reading)

structure Filing where
  id : String
  day : Nat
  limit : Option Nat := none

/-- Серия заявлений на остатки одной пары требований. Исходная
книга встречного требования, основание и трактовка общие. -/
structure File (P Q R : Type) where
  plan : String → Line P Q R
  docs : List String
  source : String → BatchRepayments.Payment P
  ids : List String
  receipt : String
  cash : Cash P Q R
  template : Request P
  reading : Reading

variable {P Q R : Type} [DecidableEq P] (f : File P Q R)

def face := ThirdPartyClaims.amount f.cash.history.toFile
def paymentsTo (day : Nat) :=
  BatchAfterDates.through f.plan f.docs f.source f.receipt f.ids (day-1)
def active :=
  ((f.template.other.findDuty f.template.notice.active.target).toOption.map
    (fun d => d.case.schedule.units)).getD 0

theorem monotone (i j : Nat) (le : i ≤ j) : paymentsTo f i ≤ paymentsTo f j :=
  BatchAfterDates.monotone _ _ _ _ _ _ _ (Nat.sub_le_sub_right le 1)

def request (used : Nat) (h : Filing) : Request P :=
  let n := f.template.notice
  let lo := offset (paymentsTo f) (face f) used h.day
  {f.template with day := h.day,notice := {n with
    id := h.id,delivery := .received h.day,orderInDay := 0,limit := h.limit,
    active := {n.active with extent := .part ⟨used,active f⟩},
    passive := {n.passive with extent := .part ⟨lo,face f⟩}}}

def input (used : Nat) (h : Filing) :=
  facts f.plan f.docs f.source f.ids f.receipt f.cash (request f used h) f.reading

noncomputable def assess (used : Nat) (h : Filing) :=
  let a := input f used h
  AssignedSetoff.assessOn a.history.price a.history.other a.history.basis a.history.notice
    a.reading.1 a.history.awareness a.reading.2

def block (h : Filing) (z : AssignedSetoff.Result P) : Block :=
  ⟨h.id,h.day,z.ledger.entries⟩

noncomputable def replay : Nat → List Filing → Option (List Block)
  | _,[] => some []
  | used,h::hs => do
    let .ok (some z) := assess f used h | none
    let b := block h z
    let tail ← replay (used+b.amount) hs
    return b :: tail

abbrev Case (P : Type) := Assessment (BatchParagraphs.Input P) Unit
variable (a : Case P)

def basis (used : Nat) (h : Filing) :=
  scope f.plan f.docs f.source f.ids f.receipt f.cash (request f used h) f.reading a

def valid : Nat → List Filing → List Block → Prop
  | _,[],[] => True
  | used,h::hs,b::bs => basis f a used h ∧ valid (used+b.amount) hs bs
  | _,_,_ => False

def domain (hs : List Filing) :=
  f.template.notice.active.extent = .whole ∧ f.template.notice.passive.extent = .whole ∧
  ∃ bs, replay f 0 hs = some bs ∧ valid f a 0 hs bs ∧
    checked (paymentsTo f) (active f) (face f) 0 0 bs

theorem unpack (used : Nat) (h : Filing) (hs : List Filing) (bs : List Block)
    (run : replay f used (h::hs) = some bs) :
    ∃ z tail, AssignedBar.produced (input f used h) z ∧ bs = block h z :: tail ∧
      replay f (used+(block h z).amount) hs = some tail := by
  rw [replay] at run
  cases eq : assess f used h with
  | error => rw [eq] at run; contradiction
  | ok r =>
    cases r with
    | none => rw [eq] at run; contradiction
    | some z =>
      rw [eq] at run
      cases e : replay f (used+(block h z).amount) hs with
      | none => simp [e] at run
      | some tail =>
        refine ⟨z,tail,eq,?_,e⟩
        simpa [e] using (Eq.symm run)

end Obligations.Audit.BatchSetoffSeries
