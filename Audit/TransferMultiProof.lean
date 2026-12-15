import Audit.TransferMulti

namespace Obligations.Audit.TransferMulti
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferArchive (material record)
open TransferContinuation (Plan Result)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (k : Case P) (stop seen : Moment) (p : Plan P) (b : Book P) (r : Result P)

theorem allClear (xs : List (Wire P)) :
    xs.find? (fun v => !check k seen v) = none ↔ ∀ v ∈ xs, clear k seen v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : check k seen x <;> simp [List.find?,h,ih,← check_iff] at *

def accepts :=
  stop.before k.row.time = false ∧ k.row.time.before p.proposal.move.effective = true ∧
  archive k (cutoff k stop p) seen = .ok b ∧ (∀ v ∈ wires k b, clear k seen v) ∧
  TransferContinuation.inspect k (cutoff k stop p) stop seen p = .ok r

theorem exact : evaluate k stop seen p = .ok (b,r) ↔ accepts k stop seen p b r := by
  constructor
  · intro h
    unfold evaluate at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i time
    simp at time
    split at h <;> try contradiction
    rename_i x old
    split at h <;> try contradiction
    rename_i clean
    split at h <;> try contradiction
    rename_i z act
    cases h
    exact ⟨time.1,time.2,old,(allClear ..).mp clean,act⟩
  rintro ⟨date,before,old,good,act⟩
  simp [evaluate,date,before,old,(allClear ..).mpr good,act]

theorem covers (ok : accepts k stop seen p b r) (v : Wire P) :
    v ∈ b.lines.map Line.wire ↔ v ∈ k.contest.original ∧
      k.row.time.before v.time = true ∧ inside k stop p v = true := by
  obtain ⟨date,start,old,_,_⟩ := ok
  have limit := bounds k stop p date start k.contest.original
  change _ ∧ stop.before (cutoff k stop p) = false ∧
    (cutoff k stop p).before p.proposal.move.effective = true ∧ _ at limit
  obtain ⟨_,hi,lt,all⟩ := limit
  rw [covered _ _ _ _ _ ((run_iff ..).mp old) v]
  constructor
  · rintro ⟨m,right,after,le⟩
    refine ⟨m,after,?_⟩
    simp [inside,material,right] at *
    simp [Moment.before] at hi lt le ⊢
    omega
  rintro ⟨m,after,h⟩
  have right : v.right = k.contest.bundle.link.origin.target.duty := by
    simp [inside] at h; exact h.1.1
  exact ⟨m,right,after,all v m h⟩

theorem conserved (ok : accepts k stop seen p b r) :
    r.retained + r.acquired + r.performance + r.identity =
      k.contest.bundle.link.origin.principal ∧
    r.seller = b.title.recipient ∧ r.retained + r.acquired ≤ b.last.due ∧
      b.last.identity ≤ r.identity ∧ b.last.discharged - b.last.identity ≤ r.performance := by
  obtain ⟨_,_,old,_,act⟩ := ok
  obtain ⟨sum,x,h,rest⟩ := TransferContinuation.conserved _ _ _ _ _ _ act
  cases Except.ok.inj (h.symm.trans old)
  exact ⟨sum,rest⟩

end Obligations.Audit.TransferMulti
