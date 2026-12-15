import Audit.BookArchiveSearch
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

def loads (profile : Profile) (a : Archive P) (reqs : I → Request P B) :=
  ∀ i, ArchiveIntake.load a (reqs i) profile = some (ps i)

def reconstructible (profile : Profile) := ∃ a reqs, loads ps profile a reqs

def calculated := ∀ i, processing (ps i) = some (vs i)
def legal (profile : Profile) := ∀ i, ready (ps i) profile

theorem records (profile : Profile) (a : Archive P) :
    (∃ reqs, loads ps profile a reqs) ↔
      legal ps profile ∧ ∃ ws, calculated ps ws ∧ ∀ i, recordedIn (ps i) (ws i) a := by
  constructor
  · rintro ⟨reqs,g⟩
    have h (i) := (ArchiveIntake.archive_exact (ps i) a profile).mp ⟨reqs i,g i⟩
    exact ⟨fun i => (h i).1,fun i => Classical.choose (h i).2,
      fun i => (Classical.choose_spec (h i).2).1,fun i => (Classical.choose_spec (h i).2).2⟩
  rintro ⟨ok,ws,run,h⟩
  have one (i) := (ArchiveIntake.archive_exact (ps i) a profile).mpr ⟨ok i,ws i,run i,h i⟩
  exact ⟨fun i => Classical.choose (one i),fun i => Classical.choose_spec (one i)⟩

theorem representation (profile : Profile) :
    reconstructible ps profile ↔ legal ps profile ∧ compatibleKeys ps ∧
      ∃ ws clock ids, calculated ps ws ∧ schedule ps ws clock ∧ covered ps ws ids clock := by
  constructor
  · rintro ⟨a,u⟩
    obtain ⟨localOK,ws,run,h⟩ := (records ps profile a).mp u
    obtain ⟨ok,c,ids,t,m⟩ := (archiveCriterion ps ws).mp ⟨a,h⟩
    exact ⟨localOK,ok,ws,c,ids,run,t,m⟩
  rintro ⟨localOK,ok,ws,c,ids,run,t,m⟩
  obtain ⟨a,h⟩ := (archiveCriterion ps ws).mpr ⟨ok,c,ids,t,m⟩
  exact ⟨a,(records ps profile a).mpr ⟨localOK,ws,run,h⟩⟩

variable (ids : List I) (locked : I → Bool)
def agreement := ∀ i j, locked i = true → locked j = true →
    courtId (ps i).q = courtId (ps j).q →
    decideAmount (ps i).q (ps i).wish = decideAmount (ps j).q (ps j).wish

theorem choices (profile : Profile) (a : Archive P) (reqs : I → Request P B)
    (h : loads ps profile a reqs) :
    (∃ f, preserves a reqs profile locked f) ↔ agreement ps locked := by
  rw [pairCriterion]
  unfold agreement
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [together,h i,h j]
  cases locked i <;> cases locked j <;> simp [ArchiveIntake.compatible]
  by_cases e : courtId (ps i).q = courtId (ps j).q <;> simp [e]

def solved := ∃ a reqs, loads ps sarbash a reqs ∧ ∃ ok, certificate a reqs locked ids ok

theorem solve105 (cover : ∀ i, i ∈ ids) :
    solved ps ids locked ↔ reconstructible ps sarbash ∧ agreement ps locked := by
  constructor
  · rintro ⟨a,reqs,h,g⟩
    exact ⟨⟨a,reqs,h⟩,(choices ps locked _ a reqs h).mp
      ((lock105 _ _ _ _ _ cover).mp ((sarbash105 _ _ _ _ cover).mpr g))⟩
  rintro ⟨⟨a,reqs,h⟩,g⟩
  exact ⟨a,reqs,h,(sarbash105 _ _ _ _ cover).mp
    ((lock105 _ _ _ _ _ cover).mpr ((choices ps locked _ a reqs h).mpr g))⟩

end Family
end Obligations.Audit.BookFill.ArchiveIntake
