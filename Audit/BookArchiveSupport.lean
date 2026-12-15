import Audit.BookArchiveAssemble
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

private def cross {X Y : Type} (xs : List X) (ys : List Y) :=
  xs.bind fun x => ys.map fun y => (x,y)

private theorem paired {X Y : Type} {xs : List X} {ys : List Y} {x : X} {y : Y}
    (h : x ∈ xs) (g : y ∈ ys) : (x,y) ∈ cross xs ys :=
  (Composition.member_bind ..).mpr ⟨_,h,List.mem_map.mpr ⟨_,g,rfl⟩⟩

private theorem representatives {X : Type} (f : I → X) (xs : List X) :
    ∃ ids : List I, ∀ i, f i ∈ xs → ∃ j ∈ ids, f j = f i := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ids,k⟩ := ih
    by_cases hit : ∃ j, f j = x
    · obtain ⟨j,rfl⟩ := hit
      refine ⟨j::ids,?_⟩
      intro i m
      rcases List.mem_cons.mp m with e|v
      · exact ⟨j,.head _,e.symm⟩
      obtain ⟨l,u,g⟩ := k i v
      exact ⟨l,.tail _ u,g⟩
    exact ⟨ids,fun i m => k i ((List.mem_cons.mp m).resolve_left (fun e => hit ⟨i,e⟩))⟩

theorem finiteSupport (a : Archive P) (h : ∀ i, recordedIn (ps i) (vs i) a) :
    ∃ clock ids, schedule ps vs clock ∧ covered ps vs ids clock := by
  obtain ⟨clock,s,w⟩ := readClock ps vs a h
  let values := none :: a.amounts.map (fun x => some x.2)
  let data := cross a.journal.payments (cross a.courts (cross a.banks (cross values a.journal.sales)))
  let f := fun i => ((ps i).p,(ps i).q,bank ps i,(ps i).difference,row ps vs clock i)
  have hits (i) : f i ∈ data := by
    obtain ⟨p,q,b,_,e⟩ := h i
    refine paired (Union.selected _ _ _ p).1 (paired (Union.selected _ _ _ q).1
      (paired (Union.selected _ _ _ b).1 (paired ?_ (w i))))
    cases k : (ps i).difference with
    | none => exact .head _
    | some n =>
      have m := (singled ..).mp (e n k)
      have u : (bankId (bank ps i),n) ∈ a.amounts := by
        apply (amount_mem ..).mp
        unfold Common.values bank
        rw [m]
        exact .head _
      exact List.Mem.tail _ (List.mem_map.mpr ⟨_,u,rfl⟩)
  obtain ⟨ids,all⟩ := representatives f data
  refine ⟨clock,ids,s,?_⟩
  intro i
  obtain ⟨j,m,e⟩ := all i (hits i)
  exact ⟨j,m,by simpa only [f,Prod.mk.injEq] using e⟩

theorem archiveCriterion :
    (∃ a, ∀ i, recordedIn (ps i) (vs i) a) ↔
      compatibleKeys ps ∧ ∃ clock ids, schedule ps vs clock ∧ covered ps vs ids clock := by
  constructor
  · exact fun ⟨a,h⟩ => ⟨required ps vs a h,finiteSupport ps vs a h⟩
  rintro ⟨ok,clock,ids,time,cover⟩
  exact ⟨_,Family.sufficient ps vs ids clock cover ok time⟩
end Family
end Obligations.Audit.BookFill.ArchiveIntake
