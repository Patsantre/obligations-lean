import Audit.BookPayersExpand
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


def singleDate := ∀ r ∈ free cs, r.atTime = t

def namedOK := ∀ u k, direct cs u k ≤ gross ls u k

theorem usage (ps : List (Posting K)) (time : ∀ r ∈ ps, r.row.atTime = t)
    (u : Moment) (k : K) :
    used ps u k = if u.before t then 0 else
      received ps .principal k + received ps .surety k := by
  induction ps with
  | nil => simp [used,received,sum]
  | cons p ps ih =>
    obtain ⟨r,g⟩ := p
    have atT : r.atTime = t := time _ (.head _)
    have step := ih (fun a m => time _ (.tail _ m))
    cases h : u.before t <;> cases q : r.payer <;>
      simp [used,atT,h,receipt,q] at step ⊢ <;> omega

theorem legal (date : singleDate cs t) (ps : List (Posting K))
    (h : accounts (ids ls cs) (free cs) ps) :
    Legal ls cs ps ↔ namedOK ls cs ∧
      ∀ k, received ps .principal k + received ps .surety k ≤ cap ls cs t k := by
  have time (p : Posting K) (m : p ∈ ps) :=
    date p.row (by rw [←h.1];exact List.mem_map_of_mem _ m)
  constructor
  · intro ok
    refine ⟨fun u k => Nat.le_trans (Nat.le_add_right ..) (ok.2 u k),?_⟩
    intro k
    apply (cap_spec ..).mpr
    intro u le
    have z := ok.2 u k
    rw [usage t ps time,le] at z
    simp at z
    unfold spare
    omega
  rintro ⟨valid,bound⟩
  refine ⟨h,fun u k => ?_⟩
  rw [usage t ps time]
  have good := valid u k
  cases e : u.before t with
  | true => simpa using good
  | false =>
    have l := (cap_spec ..).mp (bound k) u e
    simp
    unfold spare at l
    omega

end Obligations.Audit.BookPayers
