import Audit.TransferMultiJoint

namespace Obligations.Audit.TransferMulti
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferArchive (material record)
open TransferContinuation (Plan Result)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (k : Case P) (stop seen : Moment) (p : Plan P) (b : Book P) (r : Result P)

/-- Для каждой проводки с известной оценкой из исходного журнала
имеется согласованный ответ о долге и риске на её дату. -/
theorem everyReceipt (ok : evaluate k stop seen p = .ok (b,r))
    (v : Wire P) (m : v ∈ k.contest.original)
    (right : v.right = k.contest.bundle.link.origin.target.duty)
    (start : v = k.row ∨ k.row.time.before v.time = true)
    (limit : stop.before v.time = false)
    (f : DebtorFinding String P) (listed : f ∈ k.contest.evidence)
    (id : f.receipt = v.id) (same : f.right = v.right)
    (known : seen.before f.knownOn = false) :
    v.time.before p.proposal.move.effective = true ∧
    ∃ a o, (v,a) ∈ snapshots k b ∧ witnessAt k seen b v a o ∧
      (∀ z, witnessAt k seen b v a z → z = o) ∧
      a.due + a.discharged = k.contest.bundle.link.origin.principal ∧
      r.retained + r.acquired ≤ a.due := by
  have good := (exact ..).mp ok
  have le : (cutoff k stop p).before v.time = false := by
    cases t : (cutoff k stop p).before v.time
    · rfl
    have later := TransferContinuation.noIgnoredFinding _ _ _ _ _ _ good.2.2.2.2
      v m right t limit f listed id same
    simp [known] at later
  have lt := (bounds k stop p good.1 good.2.1 k.contest.original).2.2.1
  change (cutoff k stop p).before p.proposal.move.effective = true at lt
  have before : v.time.before p.proposal.move.effective = true := by
    simp [Moment.before] at lt le ⊢; omega
  have dispute : contested k seen v := by
    left
    unfold named
    apply List.any_eq_true.mpr
    exact ⟨f,List.mem_filter.mpr ⟨listed,by simp [known]⟩,decide_eq_true ⟨same,id⟩⟩
  have cap := (conserved _ _ _ _ _ _ good).2.2.1
  obtain ⟨_,_,_,_,_,_,initial,trail,_⟩ := (run_iff ..).mp good.2.2.1
  have state : ∃ a, (v,a) ∈ snapshots k b ∧
      a.due + a.discharged = k.contest.bundle.link.origin.principal ∧ b.last.due ≤ a.due := by
    rcases start with eq|after
    · subst v
      have total := (accounts _ _ _ _ _ _ _ trail).2.2.1
      obtain ⟨_,_,_,_,_,⟨_,principal,_⟩,bal⟩ := initial
      refine ⟨b.start,.head _,?_,?_⟩
      · rw [← bal]; exact principal
      unfold Book.last
      omega
    have mem := (covers _ _ _ _ _ _ good v).mpr ⟨m,after,by simp [inside,right,limit,before]⟩
    obtain ⟨l,ml,e⟩ := List.mem_map.mp mem
    have sum := (atEveryRow _ _ _ _ _ _ _ trail l ml).2.2
    refine ⟨l.after,.tail _ (List.mem_map.mpr ⟨l,ml,by simp [e]⟩),sum,?_⟩
    unfold Book.last
    clear cap
    generalize b.lines = ls at trail ml ⊢
    generalize b.start = a at trail ⊢
    generalize k.row.time = t at trail
    generalize suffix k.row _ = ws at trail
    induction ls generalizing a t ws with
    | nil => contradiction
    | cons x xs ih =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        obtain ⟨_,tail⟩ := trail
        rw [finish]
        rcases List.mem_cons.mp ml with eq|rest
        · subst l
          have d := (accounts _ _ _ _ _ _ _ tail).2.2.1
          omega
        exact ih rest _ _ _ tail
  obtain ⟨a,ma,total,endLe⟩ := state
  obtain ⟨o,w,unique⟩ := simultaneous _ _ _ _ _ _ good v a ma dispute
  exact ⟨before,a,o,ma,w,unique,total,Nat.le_trans cap endLe⟩

end Obligations.Audit.TransferMulti
