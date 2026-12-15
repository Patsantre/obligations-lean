import Audit.BookArchiveIndex
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Sales.Timed.OrderAudit
open Sales.Timed.OrderAudit.FromForm.Common.Union
namespace Family
variable (ps : I → Packet P B) (vs : I → Result String P)

attribute [local instance] bankEq sheetEq
def keyOf (b : BankEntry P) : BankId P := bankId b
variable (ids : List I) (clock : I → Clock)
def differences := ids.bind fun i => adjustment (ps i)
def build : Archive P :=
  ⟨⟨coalesce payKey (ids.map fun i => (ps i).p),sales (ids.map (row ps vs clock))⟩,
    coalesce keyOf (ids.map (bank ps)),coalesce courtId (ids.map fun i => (ps i).q),
    Sales.Timed.OrderAudit.distinct (differences ps ids)⟩

def covered := ∀ i, ∃ j ∈ ids, (ps j).p = (ps i).p ∧ (ps j).q = (ps i).q ∧
  bank ps j = bank ps i ∧ (ps j).difference = (ps i).difference ∧
  row ps vs clock j = row ps vs clock i

theorem sufficient (cover : covered ps vs ids clock) (ok : compatibleKeys ps)
    (time : schedule ps vs clock) (i : I) : recordedIn (ps i) (vs i) (build ps vs ids clock) := by
  obtain ⟨k,m,p,q,b,d,s⟩ := cover i
  refine ⟨?_,?_,?_,⟨row ps vs clock i,?_,rfl,rfl,rfl⟩,?_⟩
  · apply lookup payKey _ _ (List.mem_map.mpr ⟨k,m,p⟩)
    · rintro _ h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact (ok i j).1
    intro y
    simp [payKey]
  · apply lookup courtId _ _ (List.mem_map.mpr ⟨k,m,q⟩)
    · rintro _ h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact (ok i j).2.1
    intro y
    simp
  · apply lookup keyOf _ _ (List.mem_map.mpr ⟨k,m,b⟩)
    · rintro _ h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact (ok i j).2.2.1
    intro y
    simp [keyOf,bank]
  · apply make_winner _ _ _ _ _ (List.mem_map.mpr ⟨k,m,s⟩) (time i).1
    intro z h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact (time i).2 j
  intro n e
  apply (singled ..).mpr
  apply one_at
  · apply (Composition.member_bind ..).mpr
    refine ⟨k,m,?_⟩
    unfold bank at b
    simp [adjustment,d,e,b]
  intro y h
  obtain ⟨j,_,u⟩ := (Composition.member_bind ..).mp h
  cases g : (ps j).difference with
  | none => simp [adjustment,g] at u
  | some z =>
    simp [adjustment,g] at u
    exact (ok i j).2.2.2 u.1.symm n y e (by rw [g,u.2])

end Family
end Obligations.Audit.BookFill.ArchiveIntake
