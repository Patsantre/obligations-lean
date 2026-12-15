import Audit.BookSyncSystem
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
local notation "rows₀" => fun i => BookPositive.summarize (zs i) (held i)

def aligned (ids : List I) :=
  ids.all (fun i => Desk.agrees (some (mainRow d)) (BookPositive.summarize (zs i) (held i)))

variable [DecidableEq K]

def check (ids : List I) := checkLedger zs held keys docs a d ids && aligned zs held d ids

theorem check_exact (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    check zs held keys docs a d ids = true ↔ solution zs held keys docs a d := by
  rw [check,Bool.and_eq_true,ledger_exact zs held keys docs a ha d ids cover,
    system_iff zs held keys docs a d ha]
  simp only [aligned,List.all_eq_true]
  constructor
  · rintro ⟨⟨ok,found⟩,all⟩
    obtain ⟨mem,times⟩ := (family105 zs held keys docs a ha d ok).mp found
    exact ⟨ok,mem,times,fun i => all i (cover i)⟩
  rintro ⟨ok,mem,times,all⟩
  exact ⟨⟨ok,(family105 zs held keys docs a ha d ok).mpr ⟨mem,times⟩⟩,fun i _ => all i⟩

def options (ids : List I) :=
  (solutions a.history.rows).filter (fun n => check zs held keys docs a n ids)

theorem list_exact (ha : BookSemantic.model.admissible a) (ids : List I) (cover : ∀ i, i ∈ ids) :
    d ∈ options zs held keys docs a ids ↔ solution zs held keys docs a d := by
  rw [options,List.mem_filter,check_exact zs held keys docs a d ha ids cover]
  exact and_iff_right_of_imp (fun h => ((system_iff zs held keys docs a d ha).mp h).2.1)

theorem forced {x : Row} {i : I} (ok : solution zs held keys docs a d)
    (read : BookPositive.summarize (zs i) (held i) = some x) :
    (x.hearing = (mainRow d).hearing → ∀ n, x.award = some n → n = some 16) ∧
    (x.loss = (mainRow d).loss → ∀ n, x.amount = some n → n = d) := by
  obtain ⟨_,k,_,h⟩ := ok
  obtain ⟨rows,done,reg⟩ := (read_all _ _ _ _ _ _ h).2.1
  have eq : rows i = x := Option.some.inj ((done i).symm.trans read)
  subst x
  have p : compatibleRows (rows i) (mainRow d) :=
    Desk.together (records reg (some i)) (records reg none)
  exact ⟨fun e n v => p.1 e n _ v rfl,fun e n v => p.2 e n _ v rfl⟩

end Obligations.Audit.BookSync
