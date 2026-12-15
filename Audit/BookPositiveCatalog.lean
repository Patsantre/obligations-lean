import Audit.BookPositivePacket
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open Versions
variable {I K : Type} [DecidableEq K]
variable (zs : I → Desk.Form P B) (held : I → Bool) (key : I → K) (files : I → Evidence P T)

def archive :=
  ∃ (ps : I → Packet P B) (k : Desk.Register) (index : K → Option (AssignedSetoff.Result P)),
    BookSetoffIntake.faithful zs key index ∧
    ∀ i, validForm (ps i) (zs i) ∧
      Desk.recordedBy k (row (ps i) (held i)) ∧
      ∃ x, solves (ps i).fin (files i) (ps i).terms x

def conditions :=
  Desk.consistent (fun i => summarize (zs i) (held i)) ∧
    (∀ i, supported (zs i).fin (files i)) ∧
    ∃ index, BookSetoffIntake.faithful zs key index

theorem consistent_iff : archive zs held key files ↔ conditions zs held key files := by
  constructor
  · rintro ⟨ps,k,index,faith,all⟩
    refine ⟨⟨fun i => row (ps i) (held i),
      fun i => (summary_exact ..).mpr ⟨ps i,(all i).1,rfl⟩,
      fun i j => Desk.together (k := k) (all i).2.1 (all j).2.1⟩,?_,index,faith⟩
    intro i
    have eq : (ps i).fin = (zs i).fin := congrArg (fun a : Desk.Form P B => a.fin) (all i).1.1.1
    obtain ⟨x,h⟩ := (all i).2.2
    rw [← eq]
    exact (execution_exact ..).mp h.1
  rintro ⟨⟨rows,read,pairs⟩,auth,index,faith⟩
  have localInfo (i) := (summary_exact _ _ _).mp (read i)
  let ps := fun i => (localInfo i).choose
  have data (i) : validForm (ps i) (zs i) ∧ row (ps i) (held i) = rows i :=
    (localInfo i).choose_spec
  obtain ⟨court,hc⟩ := Desk.registry (fun i => (rows i).hearing) (fun i => (rows i).award)
    (fun i j => (pairs i j).1)
  obtain ⟨bank,hb⟩ := Desk.registry (fun i => (rows i).loss) (fun i => (rows i).amount)
    (fun i j => (pairs i j).2)
  refine ⟨ps,⟨court,bank⟩,index,faith,fun i => ⟨(data i).1,?_,?_⟩⟩
  · rw [(data i).2]
    exact ⟨fun x h => (hc _ _).mpr ⟨i,rfl,h⟩,fun x h => (hb _ _).mpr ⟨i,rfl,h⟩⟩
  have eq : (ps i).fin = (zs i).fin := congrArg (fun a : Desk.Form P B => a.fin) (data i).1.1.1
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,ready⟩,_⟩ := (usable_exact _).mp (data i).1.2.2
  rw [(data i).1.2.1] at ready
  apply (exists_iff _ _ _ ready).mpr
  rw [eq,supported_exact]
  exact auth i

end Obligations.Audit.BookPositive
