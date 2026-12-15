import Audit.BookPositiveCatalog
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

variable {I K : Type} [DecidableEq K]
variable (zs : I → Desk.Form P B) (held : I → Bool) (key : I → K) (files : I → Evidence P T)

def check (ids : List I) :=
  let rows := ids.map (fun i => summarize (zs i) (held i))
  ids.all (fun i => decide (inspect (zs i).fin (files i) = none)) &&
  ids.all (fun i => ids.all (fun j =>
    decide (key i = key j → (zs i).fin.assignment = (zs j).fin.assignment))) &&
  rows.all (fun a => rows.all (Desk.agrees a))

theorem check_exact (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held key files ids = true ↔ archive zs held key files := by
  rw [consistent_iff]
  simp only [check,conditions,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    supported_exact,index_exact,Desk.pairwise,List.mem_map]
  constructor
  · rintro ⟨⟨localOK,same⟩,pairs⟩
    exact ⟨fun i j => pairs _ ⟨i,cover i,rfl⟩ _ ⟨j,cover j,rfl⟩,
      fun i => localOK i (cover i),fun i j => same i (cover i) j (cover j)⟩
  rintro ⟨pairs,localOK,same⟩
  refine ⟨⟨fun i _ => localOK i,fun i _ j _ => same i j⟩,?_⟩
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  exact pairs i j

theorem conservative105 :
    BookSetoffIntake.solution zs held key files ↔ archive zs held key files ∧
      ∀ i, (zs i).fin.notice.active.limitationExpired.atTime (zs i).fin.date = some true := by
  rw [consistent_iff,conditions,BookSetoffIntake.solution,Desk.criterion]
  constructor
  · rintro ⟨⟨rows,done,pairs⟩,auth,unique⟩
    have both (i) := (extends_old _ _ _).mp (done i)
    exact ⟨⟨⟨rows,fun i => (both i).1,pairs⟩,auth,unique⟩,fun i => (both i).2⟩
  rintro ⟨⟨⟨rows,done,pairs⟩,auth,unique⟩,expired⟩
  exact ⟨⟨rows,fun i => (extends_old ..).mpr ⟨done i,expired i⟩,pairs⟩,auth,unique⟩

theorem all_rows (ok : archive zs held key files) (i : I) :
    let z := zs i
    (∃ x, solves z.fin (files i) z.terms x) ∧
    ∀ x, solves z.fin (files i) z.terms x → balanced z.fin x := by
  obtain ⟨ps,_,_,_,all⟩ := ok
  have eq := (all i).1.1.1
  have fin : (ps i).fin = (zs i).fin := congrArg (fun a : Desk.Form P B => a.fin) eq
  have terms : (ps i).terms = (zs i).terms := congrArg (fun a : Desk.Form P B => a.terms) eq
  exact ⟨by rw [← fin,← terms]; exact (all i).2.2,
    fun x h => balance _ _ _ x h⟩
end Obligations.Audit.BookPositive
