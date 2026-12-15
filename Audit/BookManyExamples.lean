import Audit.BookManySolver
namespace Obligations.Audit.BookManyExamples
open BookAcrossPayments BookAfterCut BookManyPayments BookManySolver
open BookSameData (bill minorFile firstDay)
open BookEditionsTests (points)
open BookNetReceipts (opening)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

inductive Slot where | left | one | two | right deriving DecidableEq
def slots : List Slot := [.left,.one,.two,.right]
theorem allSlots (i : Slot) : i ∈ slots := by cases i <;> decide
abbrev Question := Entry minorFile opening

def bridge : Slot → Question
  | .left => ⟨[pVersion issue],0,500⟩
  | .one => ⟨[pVersion issue,mVersion issue],0,500⟩
  | .two => ⟨[mVersion issue,sVersion issue],0,500⟩
  | .right => ⟨[sVersion issue],0,500⟩

def pinned : List (Slot × Nat) := [(.left,300),(.right,200)]

def solution (a : Slot → Question) (f : Slot → Nat) :=
  solves .common (fixed []) (requests a) bill [] points f

theorem ranges :
    report .common [] bridge slots = some [(0,300),(0,300),(0,300),(0,300)] := by decide

theorem choices :
    (∃ f, solution bridge f ∧ f .left = 300) ∧
    (∃ f, solution bridge f ∧ f .right = 200) ∧
    ¬ ∃ f, solution bridge f ∧ f .left = 300 ∧ f .right = 200 := by
  obtain ⟨_,_,u,_⟩ := bands105 .common [] bridge slots bill [] points allSlots firstDay rfl bg _ ranges
  refine ⟨⟨_,u,by decide⟩,?_,?_⟩
  · have t := (bands105 .common [] bridge slots bill [] points allSlots firstDay rfl bg _ ranges).2.2.2
    exact (t .right 200).mpr (by decide)
  rintro ⟨f,h,b,c⟩
  have no : compatible .common [] bridge slots pinned = false := by decide
  have pass := (compatible105 .common [] bridge slots bill [] points allSlots firstDay rfl bg pinned).mpr
    ⟨f,h,by
      intro i n hit
      simp [pinned] at hit
      rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption⟩
  rw [no] at pass
  contradiction

def restricted (i : Slot) : Question :=
  match i with
  | .left => ⟨[pVersion issue],300,300⟩
  | .right => ⟨[sVersion issue],200,200⟩
  | _ => bridge i

def omit (skip i : Slot) : Question :=
  if skip = i then ⟨[],0,500⟩ else restricted i

theorem minimal :
    (¬ ∃ f, solution restricted f) ∧ ∀ i, ∃ f, solution (omit i) f := by
  constructor
  · rw [show solution restricted = solves .common (fixed []) (requests restricted) bill [] points from rfl]
    rw [←decision105 .common [] restricted slots bill [] points allSlots firstDay rfl bg]
    have h : report .common [] restricted slots = none := by decide
    simp [h]
  intro i
  apply (decision105 .common [] (omit i) slots bill [] points allSlots firstDay rfl bg).mp
  have h : (report .common [] (omit i) slots).isSome = true := by cases i <;> decide
  cases g : report .common [] (omit i) slots with
  | none => rw [g] at h; contradiction
  | some b => exact ⟨b,rfl⟩

end Obligations.Audit.BookManyExamples
