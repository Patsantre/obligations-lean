import Audit.BookFillTillJoint
import Audit.BookCashScopeTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]

structure Finale (P : Type) where
  account : Account P
  rival : P
  provider : P
  vote : ClaimTransfer.Statutory.Evidence
  part : Bool
  objected : Bool
  intact : Bool
  sequence : PersonalLiquidationConsistency.Sequence
  book : Discharge.Book String P
  notice : Setoff.Notice P
  date : Moment
  assignment : AssignedSetoff.Result P

inductive FinalKey where | support | thing | risk | accord | posting | bar | assigned | title | novation | release | endings
  deriving DecidableEq

def finalRoot : FinalKey → Paragraph
  | .support => ⟨.performance,12⟩
  | .thing => ⟨.liability,6⟩
  | .risk => ⟨.liability,15⟩
  | .accord => ⟨.termination,0⟩
  | .posting => ⟨.termination,3⟩
  | .bar => ⟨.termination,4⟩
  | .assigned => ⟨.termination,5⟩
  | .title => ⟨.termination,6⟩
  | .novation => ⟨.termination,7⟩
  | .release => ⟨.termination,8⟩
  | .endings => ⟨.termination,11⟩

def finalKeys : List FinalKey := [.support,.thing,.risk,.accord,.posting,.bar,.assigned,.title,.novation,.release,.endings]
theorem final_distinct : ∀ i j, finalRoot i = finalRoot j → i = j := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

theorem final_root (i : FinalKey) : finalRoot i ∈ roots := by
  have h := leader_root (finalRoot i)
  cases i <;> exact h

local instance : DecidableEq Chapter := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    exact isFalse (by intro eq; cases eq; exact num rfl)
  exact isFalse (by intro eq; cases eq; exact same rfl)

theorem last_rows (j : Paragraph) (left : tillLeft j = true) (root : j ∈ roots) :
    ∃ i, finalRoot i = j := by
  have test : roots.all (fun n => !tillLeft n || finalKeys.any (fun i => decide (finalRoot i = n))) = true := rfl
  have h := List.all_eq_true.mp test j root
  simp [left] at h
  obtain ⟨i,_,eq⟩ := h
  exact ⟨i,eq⟩

theorem final_left (i : FinalKey) : tillLeft (finalRoot i) = true := by cases i <;> rfl

def finalArgs (P : Type) [DecidableEq P] : (i : FinalKey) → (entry (finalRoot i)).schema.Parameters
  | .support => ⟨P,Unit,Unit,inferInstance,PUnit.unit⟩
  | .thing => ⟨String,P,SaleAct String,inferInstance,inferInstance,inferInstance,PUnit.unit⟩
  | .risk => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
  | .posting | .bar | .title | .novation => ⟨P,inferInstance,PUnit.unit⟩
  | .assigned => ⟨P,PUnit.unit⟩
  | .accord | .release | .endings => PUnit.unit

abbrev finalCell (P : Type) [DecidableEq P] (i : FinalKey) := instanceAt (finalRoot i) (finalArgs P i)

variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
local notation "A" => f.account
local notation "N" => f.notice
local notation "B" => f.book
local notation "D" => f.date
local notation "V" => f.provider
local notation "E" => f.vote

def finalCut : FinalKey → Moment
  | .support => BookExit.t A 1
  | .thing => BookExit.t A 8
  | .risk | .novation => BookExit.t A 4
  | .accord => ⟨4,0⟩
  | .title => BookExit.t A 3
  | .release => ⟨2,0⟩
  | .endings => ⟨5,0⟩
  | _ => D

def finalKnown : FinalKey → Moment
  | .support | .risk | .novation => BookExit.t A 6
  | .thing => BookExit.t A 9
  | .title => BookExit.t A 3
  | .accord | .release | .endings => ⟨6,0⟩
  | _ => D

def finalFacts : (i : FinalKey) → (finalCell P i).History
  | .support => (support A).history
  | .thing => race A f.rival
  | .risk => risk A
  | .accord => f.part
  | .posting => (B,[N])
  | .bar => (B,N)
  | .assigned => f.assignment
  | .title => (BookExit.titleAt A V f.rival 3).history
  | .novation => deed A V E
  | .release => (f.objected,f.intact)
  | .endings => f.sequence

def finalRequest (i : FinalKey) : Assessment (finalCell P i).History (finalCell P i).Reading :=
  ⟨finalFacts f i,finalCut f i,finalKnown f i,select (finalRoot i) (finalArgs P i) r t⟩

def finalValid := ∀ i, (finalCell P i).model.admissible (finalRequest f t r i)
abbrev FinalAnswers (P : Type) [DecidableEq P] := (i : FinalKey) → (finalCell P i).Outcome
def finalSolved (x : FinalAnswers P) :=
  ∀ i, Witness (finalCell P i).model (finalRequest f t r i) (x i)

end Obligations.Audit.BookFill
