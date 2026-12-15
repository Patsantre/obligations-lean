import Audit.PaymentKnowledgeJoint
import Audit.SettlementRejected
import Audit.SettlementReadings

namespace Obligations.Audit.RevisedBalances
open Consistency Composition SettlementPaths SettlementSeries SettlementReview
open SettlementBook (allowed exactLedger)
open BalanceHistory (BasisWitness Transition)
open PaymentKnowledge (Archive paid extra later inside)
open Surety (Moment)
abbrev BasisRecord := SettlementReview.Record
abbrev Policy (I : Type) := I → BasisRecord → Option Nat
variable {I : Type} [DecidableEq I]

/-- Пересчёт при тех же поступлениях. Если известны обе суммы,
изменение зачёта и остатка равно изменению основания, а изменение
зачёта компенсируется изменением избытка. -/
def restated (cash : Nat) (before after : Option Nat) (l r : Ledger) :=
  l = ledger before cash ∧ r = ledger after cash ∧
  ∀ x y, before = some x → after = some y →
    ∃ c d u v e f, l .credited = some c ∧ r .credited = some d ∧
      l .closing = some u ∧ r .closing = some v ∧
      l .excess = some e ∧ r .excess = some f ∧
      c + u + y = d + v + x ∧ c + e = d + f ∧
      (x ≤ y → c ≤ d ∧ u ≤ v ∧ f ≤ e)

theorem restate (cash : Nat) (before after : Option Nat) :
    restated cash before after (ledger before cash) (ledger after cash) := by
  refine ⟨rfl,rfl,?_⟩
  rintro x y rfl rfl
  refine ⟨min cash x,min cash y,x - min cash x,y - min cash y,
    cash - min cash x,cash - min cash y,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  omega

def reconciled (t : Date) (cash delta : Nat) (before after : Option Nat) (l r : Ledger) :=
  ∃ revised posted,
    restated cash before after l revised ∧ Transition t delta revised r ∧
    Transition t delta l posted ∧ restated (cash + delta) before after posted r

theorem reconcile (t : Date) (clock : t.knownThrough.before t.cut = false)
    (cash delta : Nat) (before after : Option Nat) :
    reconciled t cash delta before after (ledger before cash) (ledger after (cash + delta)) :=
  ⟨ledger after cash,ledger before (cash + delta),restate ..,
    BalanceHistory.transition t clock _ _ _,BalanceHistory.transition t clock _ _ _,restate ..⟩

variable (old : List Receipt) (xs : Archive I) (rs : I → Date → BasisRecord)
  (choose : Policy I) (a : Date)

def debt (i : I) (s : Date) := choose i (rs i s)

abbrev Outputs := (i : I) → (s : Date) →
  RegistryModel.Result (applications (rs i s) (paid xs s i) (debt rs choose i s))

def ready := a.knownThrough.before a.cut = false ∧ PaymentKnowledge.valid old xs a ∧
  ∀ i s, inside a s → Valid (basis (rs i s)) s

def parts (p : I × Date) : Family.Part Unit Unit (Outputs xs rs choose) :=
  let i := p.1
  let s := p.2
  let m := assessmentModel (rs i s) (paid xs s i) (debt rs choose i s)
  {Family.part m Projection.identity (fun out => out i s) with
    applies := fun t => inside t s
    localModel := {m with
      admissible := fun _ => m.admissible s
      possible := fun _ => m.possible s
      derives := fun _ => m.derives s
      gap := fun _ => m.gap s}}

def stable (out : Outputs xs rs choose) :=
  ∃ x : I → (r : BasisRecord) → Option (Answer r), ∀ i s, inside a s →
    original (rs i s) (paid xs s i) (debt rs choose i s) (out i s) = x i (rs i s)

def linked (out : Outputs xs rs choose) :=
  ∀ i s t, inside a s → inside a t → later s t →
    reconciled t (paid xs s i) (extra xs s t i) (debt rs choose i s) (debt rs choose i t)
      (out i s).1 (out i t).1

def model := Family.model (parts xs rs choose) (ready old xs rs)
  (fun t out => stable xs rs choose t out ∧ linked xs rs choose t out)

theorem atDate (out : Outputs xs rs choose) (w : Witness (model old xs rs choose) a out)
    (i : I) (s : Date) (past : inside a s) :
    Witness (assessmentModel (rs i s) (paid xs s i) (debt rs choose i s)) s (out i s) :=
  ((Family.witness_iff ..).mp w).2 (i,s) past

theorem determined (out : Outputs xs rs choose) (w : Witness (model old xs rs choose) a out)
    (i : I) (s : Date) (past : inside a s) :
    (out i s).1 = ledger (debt rs choose i s) (paid xs s i) :=
  exactLedger _ _ _ _ _ (atDate old xs rs choose a out w i s past)

end Obligations.Audit.RevisedBalances
