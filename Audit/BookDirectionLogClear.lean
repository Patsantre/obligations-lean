import Audit.BookDirectionLogReplay
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (mode : Reading)
    (prior : List (Posting K)) (a : Instruction K)
variable (as_ : List (Instruction K)) (ps qs : List (Posting K))
open BookRevisit DatedObservations

theorem unused (t : Moment) (i : K) (h : ∀ p ∈ ps, p.share i = 0) : used ps t i = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have z := ih (fun q m => h q (.tail _ m))
    simp [used] at z
    simp [used,z,h p (.head _)]

theorem clear_iff (ok : accounts (ids ls cs) (free cs) ps) :
    conflicts ls cs ps = [] ↔ Legal ls cs ps := by
  constructor
  · intro none
    refine ⟨ok,fun t i => ?_⟩
    by_cases m : i ∈ ids ls cs
    · obtain ⟨a,ma,_,e⟩ := representative (dates ls cs) t
      obtain ⟨g,d,_⟩ := stable ls cs a t e
      have u : used ps a i = used ps t i := by
        apply same (fun r : Posting K => r.row.atTime) (fun r => r.share i) ps
        intro x mx
        apply e
        apply List.mem_append_of_mem_right
        rw [←ok.1]
        simpa only [List.map_map,Function.comp] using mx
      rw [←g,←d,←u]
      apply Nat.le_of_not_lt
      intro bad
      have pos : 0 < loss ls cs ps a i := Nat.sub_pos_of_lt bad
      have mem := (entry ls cs ps a i _).mpr ⟨ma,m,pos,rfl⟩
      rw [none] at mem
      cases mem
    have off : i ∉ cs.filterMap Reimbursement.demand := fun hit =>
      m ((mem_keys ..).mpr (List.mem_append_of_mem_right _ hit))
    rw [outside _ _ _ off]
    rw [unused ps t i (fun p hp => (ok.2 p hp).2 i m)]
    simp
  intro good
  cases e : conflicts ls cs ps with
  | nil => rfl
  | cons a tail =>
    obtain ⟨t,i,n⟩ := a
    have mem : (t,i,n) ∈ conflicts ls cs ps := by rw [e];exact .head _
    have p := ((entry ..).mp mem).2.2.1
    unfold loss at p
    have := good.2 t i
    omega


end Obligations.Audit.BookDirectionLog
