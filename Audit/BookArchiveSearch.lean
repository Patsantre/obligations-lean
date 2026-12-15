import Audit.BookArchiveSupport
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

variable (ids : List I)
def testClock (c : I → Clock) :=
  ids.all fun i => visible ps i (row ps vs c i) &&
    ids.all fun j => !visible ps i (row ps vs c j) ||
      sameSale (row ps vs c j) (row ps vs c i) || decide ((c j).2 < (c i).2)

theorem test_exact (cover : ∀ i, i ∈ ids) (c : I → Clock) :
    testClock ps vs ids c = true ↔ schedule ps vs c := by
  simp only [testClock,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    sameSale_exact,decide_eq_true_iff,Bool.not_eq_true]
  constructor
  · intro test i
    obtain ⟨m,k⟩ := test i (cover i)
    refine ⟨m,?_⟩
    intro j e
    have u := k j (cover j)
    simp [e] at u
    exact u
  intro h i _
  refine ⟨(h i).1,?_⟩
  intro j _
  cases e : visible ps i (row ps vs c j) with
  | false => simp
  | true => simpa using (h i).2 j e

variable [DecidableEq I]
def clocks :=
  (FiniteConsistency.enumerate (options ps ids) (0,0) ids).filter (testClock ps vs ids)

theorem search_exact (cover : ∀ i, i ∈ ids) :
    (∃ c, c ∈ clocks ps vs ids) ↔ ∃ clock, schedule ps vs clock := by
  constructor
  · exact fun ⟨c,m⟩ => ⟨c,(test_exact _ _ _ cover c).mp (List.mem_filter.mp m).2⟩
  rintro ⟨clock,time⟩
  obtain ⟨good,ok⟩ := reduce _ _ ids cover clock time
  obtain ⟨c,m,g⟩ := FiniteConsistency.complete (options ps ids) (0,0) ids
    (truncate ps ids clock) (fun i _ => ok i)
  have e : truncate ps ids clock = c := funext (fun i => g i (cover i))
  rw [e] at good
  exact ⟨c,List.mem_filter.mpr ⟨m,(test_exact _ _ _ cover c).mpr good⟩⟩

theorem finite_exact (cover : ∀ i, i ∈ ids) :
    (∃ a, ∀ i, recordedIn (ps i) (vs i) a) ↔
      compatibleKeys ps ∧ ∃ c, c ∈ clocks ps vs ids := by
  rw [archiveCriterion,search_exact _ _ _ cover]
  exact and_congr_right (fun _ => ⟨fun ⟨c,_,h,_⟩ => ⟨c,h⟩,
    fun ⟨c,h⟩ => ⟨c,ids,h,fun i => ⟨i,cover i,rfl,rfl,rfl,rfl,rfl⟩⟩⟩)
end Family
end Obligations.Audit.BookFill.ArchiveIntake
