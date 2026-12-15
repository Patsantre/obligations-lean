import Audit.BookArchiveReplay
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

variable (ids : List I) (locked : I → Bool)
theorem finite105 [DecidableEq I] (cover : ∀ i, i ∈ ids) (run : calculated ps vs) :
    solved ps ids locked ↔ legal ps sarbash ∧ compatibleKeys ps ∧
      (∃ c, c ∈ clocks ps vs ids) ∧ agreement ps locked := by
  rw [solve105 _ _ _ cover]
  constructor
  · rintro ⟨⟨a,h⟩,same⟩
    obtain ⟨ok,ws,u,m⟩ := (records ps sarbash a).mp h
    have e : ws = vs := funext (fun i => Option.some.inj ((u i).symm.trans (run i)))
    subst ws
    obtain ⟨key,g⟩ := (finite_exact ps vs ids cover).mp ⟨a,m⟩
    exact ⟨ok,key,g,same⟩
  rintro ⟨ok,key,g,same⟩
  obtain ⟨a,h⟩ := (finite_exact ps vs ids cover).mpr ⟨key,g⟩
  exact ⟨⟨a,(records ps sarbash a).mpr ⟨ok,vs,run,h⟩⟩,same⟩

variable {forms : I → Desk.Form P B} (ds : ∀ i, OriginTrace.File (forms i) r)
def packets (i : I) := (ds i).packet
def results (i : I) := (ds i).data.result
def requests (i : I) := reissue (ds i)

theorem localValid : legal (packets ds) r := fun i =>
  ⟨(ds i).data.checks,(ds i).reading,((data_exact _).mp ⟨(ds i).data⟩).2⟩

theorem computedResults : calculated (packets ds) (results ds) :=
  fun i => (Intake.compute_exact ..).mpr (ds i).data.input.1

variable [DecidableEq I]
def restore :=
  (clocks (packets ds) (results ds) ids).head?.map (build (packets ds) (results ds) ids)

theorem restored (cover : ∀ i, i ∈ ids) (ok : compatibleKeys (packets ds))
    (a : Archive P) (h : restore ids ds = some a) :
    loads (packets ds) r a (requests ds) := by
  unfold restore at h
  cases e : clocks (packets ds) (results ds) ids with
  | nil => rw [e] at h; contradiction
  | cons c cs =>
    rw [e] at h
    cases h
    have m : c ∈ clocks (packets ds) (results ds) ids := by rw [e]; exact .head _
    have s := (test_exact _ _ _ cover c).mp (List.mem_filter.mp m).2
    have all : covered (packets ds) (results ds) ids c :=
      fun i => ⟨i,cover i,rfl,rfl,rfl,rfl,rfl⟩
    intro i
    exact encode _ _ _ (localValid ds i) (computedResults ds i)
      (Family.sufficient _ _ _ _ all ok s i) _ (ds i).original.2.1

theorem exactRestore (cover : ∀ i, i ∈ ids) :
    reconstructible (packets ds) r ↔ compatibleKeys (packets ds) ∧
      ∃ a, restore ids ds = some a ∧ loads (packets ds) r a (requests ds) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨_,ws,run,k⟩ := (records _ _ _).mp h
    have e : ws = results ds :=
      funext (fun i => Option.some.inj ((run i).symm.trans (computedResults ds i)))
    subst ws
    obtain ⟨ok,c,m⟩ := (finite_exact _ _ ids cover).mp ⟨a,k⟩
    refine ⟨ok,?_⟩
    cases g : clocks (packets ds) (results ds) ids with
    | nil => rw [g] at m; cases m
    | cons x xs =>
      have t : restore ids ds = some (build (packets ds) (results ds) ids x) := by
        rw [restore,g]; rfl
      exact ⟨_,t,restored ids ds cover ok _ t⟩
  rintro ⟨_,a,_,h⟩
  exact ⟨a,requests ds,h⟩
end Family
end Obligations.Audit.BookFill.ArchiveIntake
