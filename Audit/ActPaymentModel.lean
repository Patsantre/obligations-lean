import Audit.ActPaymentReview

namespace Obligations.Audit.ActPaymentModel
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods
open CourtAwardParagraphs CourtArchiveRealization ActPayments
variable {K P I T : Type} [DecidableEq K] [DecidableEq P]

structure Files (K P I T : Type) where
  src : I → Source K P
  acts : I → List (Entry K P)
  dates : I → T → Observation

abbrev Case (K P I T : Type) := Assessment (Files K P I T) Unit
abbrev Answers (K I T : Type) := I → (Option K → Outcome) × (T → Option Amounts)

variable (a : Case K P I T) (i : I) (t : T)

def events := known (a.history.acts i) a.knownThrough
def dates := a.history.dates i
def visible := a.cut.before (dates a i t).cut = false ∧
  a.knownThrough.before (dates a i t).known = false

def valid := a.knownThrough.before a.cut = false ∧ ∀ j,
  Ready (a.history.src j) (events a j) (dates a j) ∧ ∀ u, visible a j u

def result (out : Answers K I T) := (out i).1 (key (a.history.acts i) (dates a i t).known)
def file := view (a.history.src i) (a.history.acts i) (dates a i t)

inductive Rule where
  | award
  | posting
  | reconcile (other : T)

def required (n : Rule (T := T)) (out : Answers K I T) : Prop :=
  match n with
  | .award => AtDate (file a i t) (dates a i t) (result a i t out)
  | .posting => validRow (file a i t) (dates a i t) (result a i t out) ((out i).2 t)
  | .reconcile u => follows (dates a i u) ((out i).2 t) ((out i).2 u)

def agrees (out : Answers K I T) := ∀ j u v,
  (dates a j u).cut = (dates a j v).cut → (dates a j u).known = (dates a j v).known →
  (out j).2 u = (out j).2 v

def model (K P I T : Type) [DecidableEq K] [DecidableEq P] :
    Model (Files K P I T) Unit (Rule (T := T)) (I × T) (Answers K I T → Prop) (Answers K I T) where
  admissible := valid
  possible := agrees
  derives b n c f := f = required b c.1 c.2 n
  satisfies out _ f := f out
  gap b c := (courtRange (b.history.src c.1).hearing).admits none

def assembled (out : Answers K I T) := ∀ j,
  Realization (a.history.src j) (events a j) (dates a j) (out j).1 (out j).2

theorem same (out : Answers K I T) (w : assembled a out) : agrees a out := by
  intro j u v cut seen
  have p := ((w j).2.1 u).1
  have q := ((w j).2.1 v).1
  unfold extract at p q
  unfold view at p q
  simp only [Observation.fromFile,cut,seen] at p q
  exact Except.ok.inj (p.symm.trans q)

end Obligations.Audit.ActPaymentModel
