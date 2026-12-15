import Audit.BookPositiveFamily
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

open BookSanctionTests (ctx policy)

def entry (choice : Option Nat) (value : Int) : Row :=
  ⟨stampOf (BookSanctions.hearing (ctx policy)).assessment,some choice,
    stampOf (BookBankGap.losses BookBankGap.actual),some value⟩

def mainRow (d : Int) := entry (some 16) d

def readSheet (a : Input) (o : SheetFor a) := entry (awards o true) (bankAt o .bank)

theorem actual_row (a : Input) (d : Int) (o : SheetFor a) (h : BookLedger.result a d o) :
    readSheet a o = mainRow d := by
  have accepted := (posted_iff ..).mp (h.2.1 [])
  have front := firstRows _ _ _ _ _ _ _ _ _ accepted
  have bank := (BookLedger.decode _ _ _ _ _ _ _ _ _ accepted).2.1
  unfold readSheet mainRow
  rw [front.2.2.2.1,bank]

def extend (base : Row) (rows : I → Row) : Option I → Row
  | none => base
  | some i => rows i

def exactRegister (rows : I → Row) (k : Desk.Register) :=
  (∀ key v, k.court key = some v ↔ ∃ i, (rows i).hearing = key ∧ (rows i).award = some v) ∧
  (∀ key v, k.bank key = some v ↔ ∃ i, (rows i).loss = key ∧ (rows i).amount = some v)

theorem records {rows : I → Row} {k : Desk.Register} (h : exactRegister rows k) (i : I) :
    Desk.recordedBy k (rows i) :=
  ⟨fun _ hit => (h.1 _ _).mpr ⟨i,rfl,hit⟩,fun _ hit => (h.2 _ _).mpr ⟨i,rfl,hit⟩⟩

theorem unique_register (rows : I → Row) (u v : Desk.Register)
    (hu : exactRegister rows u) (hv : exactRegister rows v) : u = v := by
  have ext {A D : Type} (f g : A → Option D)
      (h : ∀ x y, f x = some y ↔ g x = some y) : f = g := by
    funext x
    cases e : f x with
    | some y => exact ((h x y).mp e).symm
    | none =>
      cases t : g x with
      | none => rfl
      | some y => rw [(h x y).mpr t] at e; contradiction
  have c := ext u.court v.court (fun x y => (hu.1 x y).trans (hv.1 x y).symm)
  have b := ext u.bank v.bank (fun x y => (hu.2 x y).trans (hv.2 x y).symm)
  cases u; cases v; simp_all

end Obligations.Audit.BookSync
