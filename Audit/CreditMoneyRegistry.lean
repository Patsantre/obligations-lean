import Audit.CreditMoney
import Audit.ParagraphSources

namespace Obligations.Audit.CreditMoneyRegistry
open Consistency Composition ParagraphSources PaymentAllocation PaymentConsistency
open PaymentDischargeConsistency CreditMoney

inductive Reading where
  | designated
  | whole
  deriving DecidableEq, Repr

structure Input where
  selected : Nat
  reserve : Nat
  cash : Nat
  deriving DecidableEq, Repr

def roomFor (x : Input) : Reading → Nat
  | .designated => x.selected
  | .whole => x.selected + x.reserve

def frozen (x : Input) : Reading → Nat
  | .designated => x.reserve
  | .whole => 0

def facts (x : Input) (s : Reading) : History :=
  ⟨⟨roomFor x s,frozen x s⟩,x.cash,.only .first⟩

abbrev Output := Amounts × (Account → Nat)
def answer (x : Input) (s : Reading) : Output :=
  let used := min x.cash (roomFor x s)
  result used (roomFor x s - used) (x.cash - used) (frozen x s)

variable {I : Type}
abbrev File (I : Type) := I → Input
abbrev Case (I : Type) := Assessment (File I) Reading
abbrev Index (I : Type) := Reading × I × Bool

def project (s : Reading) (i : I) : Projection (File I) Reading History Unit :=
  ⟨fun h => facts (h i) s,fun _ => ()⟩

def apps (I : Type) : Applications (Index I) (File I) Reading (I → Output) where
  number j := if j.2.2 then ⟨.performance,14⟩ else ⟨.termination,1⟩
  part j :=
    let p := project j.1 j.2.1
    if j.2.2 then
      {Family.part distribution ⟨forDistribution.facts ∘ p.facts,p.reading⟩
        (fun o => (o j.2.1).1) with applies := fun a => a.reading = j.1}
    else
      {Family.part settlement p (fun o => (o j.2.1).2) with applies := fun a => a.reading = j.1}
  registered := by
    rintro ⟨s,i,b⟩
    cases b <;> exact .direct

def domain (a : Case I) := a.knownThrough = a.cut

def ledger (a : Case I) (o : I → Output) :=
  ∀ i, reconciled (project a.reading i a) (o i).1 (o i).2

def model (I : Type) := Family.model (apps I).atParagraph domain ledger

theorem grouped (a : Case I) (o : I → Output) :
    Witness (model I) a o ↔ ∀ i, Witness combined (project a.reading i a) (o i) := by
  unfold model
  rw [Applications.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,h⟩ i
    exact (Composition.witness_iff ..).mpr
      ⟨h (a.reading,i,true) rfl,h (a.reading,i,false) rfl,ok i⟩
  intro h
  have split := fun i => (Composition.witness_iff ..).mp (h i)
  refine ⟨fun i => (split i).2.2,?_⟩
  rintro ⟨s,i,b⟩ active
  have eq : a.reading = s := by cases b <;> exact active
  subst s
  cases b
  · exact (split i).2.1
  · exact (split i).1

def answers (a : Case I) := fun i => answer (a.history i) a.reading

theorem solution (a : Case I) (ok : domain a) : Witness (model I) a (answers a) := by
  apply (grouped ..).mpr
  intro i
  obtain ⟨h,t,u,s⟩ := a
  change u = t at ok
  subst u
  exact canonical t (roomFor (h i) s) (h i).cash (frozen (h i) s)

theorem joint (I : Type) : JointlyRealizable (model I) :=
  fun a ok => ⟨answers a,solution a ok⟩

theorem unique (a : Case I) (ok : domain a) (o : I → Output) :
    Witness (model I) a o ↔ o = answers a := by
  constructor
  · intro w
    funext i
    exact combined_outcome_unique _ ((grouped ..).mp w i).1
      ((grouped ..).mp (solution a ok) i).1
  rintro rfl
  exact solution a ok

end Obligations.Audit.CreditMoneyRegistry
