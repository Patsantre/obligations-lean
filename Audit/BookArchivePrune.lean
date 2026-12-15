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

variable (ids : List I) [DecidableEq I]

def possible (i : I) :=
  (options ps ids i).filter fun c => visible ps i (event (ps i) (vs i) c.1 c.2)

def partialTest (c : I → Clock) (xs : List I) := testClock ps vs xs c

def viable : List I → List (I → Clock)
  | [] => [fun _ => (0,0)]
  | i::xs =>
    let tail := viable xs
    ((possible ps vs ids i).bind fun t => tail.map (FiniteConsistency.assign i t)).filter
      (fun c => partialTest ps vs c (i::xs))

theorem onList (c : I → Clock) (ok : schedule ps vs c)
    (g : I → Clock) (agree : ∀ i ∈ ids, g i = c i) :
    partialTest ps vs g ids = true := by
  apply List.all_eq_true.mpr
  intro i m
  refine (Bool.and_eq_true ..).mpr ⟨?_,List.all_eq_true.mpr ?_⟩
  · simp only [row,agree i m]
    exact (ok i).1
  intro j n
  simp only [row,agree i m,agree j n]
  change (!visible ps i (row ps vs c j) || sameSale (row ps vs c j) (row ps vs c i) ||
    decide ((c j).2 < (c i).2)) = true
  cases e : visible ps i (row ps vs c j) with
  | false => simp
  | true => simpa [sameSale_exact] using (ok i).2 j e

theorem retain (c : I → Clock) (ok : schedule ps vs c)
    (valid : ∀ i, c i ∈ options ps ids i) (xs : List I) :
    ∃ g ∈ viable ps vs ids xs, ∀ i ∈ xs, g i = c i := by
  induction xs with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons i xs ih =>
    obtain ⟨g,m,h⟩ := ih
    let u := FiniteConsistency.assign i (c i) g
    have e (j) (n : j ∈ i::xs) : u j = c j := by
      by_cases k : j = i
      · simp [u,FiniteConsistency.assign,k]
      simp only [u,FiniteConsistency.assign,if_neg k]
      exact h j ((List.mem_cons.mp n).resolve_left k)
    have p : c i ∈ possible ps vs ids i := List.mem_filter.mpr ⟨valid i,(ok i).1⟩
    exact ⟨u,List.mem_filter.mpr ⟨(Composition.member_bind ..).mpr
      ⟨c i,p,List.mem_map.mpr ⟨g,m,rfl⟩⟩,onList _ _ _ c ok u e⟩,e⟩

theorem viable_sound (cover : ∀ i, i ∈ ids) (c : I → Clock) (m : c ∈ viable ps vs ids ids) :
    schedule ps vs c := by
  apply (test_exact _ _ _ cover c).mp
  cases ids with
  | nil => rfl
  | cons i xs => exact (List.mem_filter.mp m).2

theorem viable_exact (cover : ∀ i, i ∈ ids) :
    (∃ c, c ∈ viable ps vs ids ids) ↔ ∃ clock, schedule ps vs clock := by
  constructor
  · exact fun ⟨c,m⟩ => ⟨_,viable_sound _ _ _ cover c m⟩
  rintro ⟨c,h⟩
  obtain ⟨ok,v⟩ := reduce _ _ _ cover c h
  obtain ⟨g,m,_⟩ := retain _ _ _ _ ok v ids
  exact ⟨g,m⟩
end Family
end Obligations.Audit.BookFill.ArchiveIntake
