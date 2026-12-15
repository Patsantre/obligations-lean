import Audit.BookRanksBanks
import Audit.BookRanksLoan
namespace Obligations.Audit.BookRanks
open Consistency Composition

open Intercreditor

/-- Отдельный идентификатор требования для каждой строки.
Один младший банк может быть держателем нескольких требований. -/
structure Entry (P K U : Type) where
  id : K
  debtor : P
  unit : U
  holder : P
  row : Row

structure Pact (P K U : Type) where
  debtor : P
  unit : U
  senior : P
  seniorFace : Nat
  seniorId : K
  junior : List (Entry P K U)
  informed : Bool
  signedByDebtor : Bool

variable {P K U : Type} (p : Pact P K U)

def bound (who : P) := who = p.senior ∨ ∃ e ∈ p.junior, e.holder = who

def distinct : List K → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ distinct xs

def scope :=
  p.signedByDebtor = false ∧ p.senior ≠ p.debtor ∧
  distinct (p.junior.map Entry.id) ∧ ∀ e ∈ p.junior,
    e.debtor = p.debtor ∧ e.unit = p.unit ∧ e.holder ≠ p.debtor ∧
    e.holder ≠ p.senior ∧ e.id ≠ p.seniorId

def valid (out : Position) := scope p ∧ matchesRows p.seniorFace (p.junior.map Entry.row) out

theorem single_scope : (∃ out, valid p out) ↔
    scope p ∧ total Row.promised (p.junior.map Entry.row) ≤ p.seniorFace := by
  constructor
  · rintro ⟨o,h,e⟩
    exact ⟨h,(possible_exact ..).mp ⟨o,e⟩⟩
  rintro ⟨h,cap⟩
  exact ⟨_,h,combine_exact _ _ cap⟩

theorem outsider (h : scope p) : ¬ bound p p.debtor := by
  rintro (e|⟨a,m,e⟩)
  · exact h.2.1 e.symm
  exact (h.2.2.2 a m).2.2.1 e

theorem knowledge (v : Bool) (out : Position) :
    valid {p with informed := v} out ↔ valid p out := Iff.rfl

theorem joined (signed : p.signedByDebtor = true) : ¬ ∃ out, valid p out := by
  rintro ⟨o,h,_⟩
  cases signed.symm.trans h.1

def prohibited (actor : P) (aimedAtBreach : Prop) := bound p actor ∧ aimedAtBreach

theorem no_duty (h : scope p) (purpose : Prop) :
    ¬ prohibited p p.debtor purpose := fun bad => outsider p h bad.1

theorem junior_duty (e : Entry P K U) (mem : e ∈ p.junior) :
    prohibited p e.holder True ∧ ¬ prohibited p e.holder False :=
  ⟨⟨.inr ⟨e,mem,rfl⟩,trivial⟩,fun h => h.2⟩

end Obligations.Audit.BookRanks
