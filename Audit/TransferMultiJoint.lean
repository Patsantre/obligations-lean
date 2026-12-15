import Audit.TransferMultiProof

namespace Obligations.Audit.TransferMulti
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferArchive (material record)
open TransferContinuation (Plan Result)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (k : Case P) (stop seen : Moment) (p : Plan P) (b : Book P) (r : Result P)

def snapshots := (k.row,b.start) :: b.lines.map (fun l => (l.wire,l.after))

def contested (v : Wire P) :=
  named k seen v = true ∨ (record (file k v) seen).allocation ≠ .ok none

def witnessAt (v : Wire P) (a : Balance) (o : TransferCommon.Outcome P) :=
  outcome (material (file k v) seen) seen o ∧
  (record (file k v) seen).allocation = .ok (some o.risk) ∧
  b.title.recipient = o.split.holder ∧ a.due = o.split.share ∧
  a.discharged = o.split.discharged ∧
  (∀ q, o.answer q ↔ TransferArchive.claimAt (file k v) o q)

theorem allocated (x : Case P) (o : TransferCommon.Outcome P)
    (got : (record x seen).combined = .ok o) :
    (record x seen).allocation = .ok (some o.risk) := by
  change TransferArchive.read (material x seen) seen = .ok o at got
  unfold TransferArchive.read at got
  split at got <;> try contradiction
  split at got <;> try contradiction
  cases got
  assumption

theorem simultaneous (ok : accepts k stop seen p b r)
    (v : Wire P) (a : Balance) (m : (v,a) ∈ snapshots k b) (dispute : contested k seen v) :
    ∃ o, witnessAt k seen b v a o ∧ ∀ z, witnessAt k seen b v a z → z = o := by
  obtain ⟨_,_,old,all,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,first,trail,_⟩ := (run_iff ..).mp old
  have data : v ∈ wires k b ∧ observed (material k seen).contest seen b.title v.time a := by
    rcases List.mem_cons.mp m with head|tail
    · cases head
      exact ⟨List.Mem.head _,first⟩
    obtain ⟨l,mem,eq⟩ := List.mem_map.mp tail
    cases eq
    exact ⟨.tail _ (List.mem_map.mpr ⟨l,mem,rfl⟩),(atEveryRow _ _ _ _ _ _ _ trail l mem).1⟩
  rcases all v data.1 with ⟨nothing,no⟩|⟨o,got,_⟩
  · rcases dispute with h|h
    · simp [no] at h
    exact False.elim (h nothing)
  have w := (TransferArchive.read_iff (material (file k v) seen) seen o).mp got
  obtain ⟨_,q,_,_,pos,⟨matchP,_⟩,eq⟩ := data.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,holder,_⟩ := matchP
  obtain ⟨⟨y,e,h,_,share,_,used,_⟩,answers⟩ := TransferArchive.details (file k v) seen o got
  change (record (file k v) seen).balance = .ok (some q) at pos
  cases Option.some.inj (Except.ok.inj (e.symm.trans pos))
  exact ⟨o,⟨w,allocated _ _ _ got,Option.some.inj (holder.symm.trans h),
    (congrArg Balance.due eq).symm.trans share,
    (congrArg Balance.discharged eq).symm.trans used,answers⟩,
    fun z other => TransferReplay.one _ _ z o other.1 w⟩

theorem noHindsight (d : List (DebtorFinding String P)) (f : List (Knowledge String P))
    (late : ∀ a ∈ d, seen.before a.knownOn = true)
    (later : ∀ a ∈ f, seen.before a.provedOn = true) :
    evaluate (TransferArchive.add k d f) stop seen p = evaluate k stop seen p := by
  let x := TransferArchive.add k d f
  have recEq (v : Wire P) : record (file x v) seen = record (file k v) seen :=
    TransferArchive.noHindsight (file k v) seen d f late later
  have checks : check x seen = check k seen := by
    funext v
    unfold check named
    rw [recEq,TransferArchive.material_unchanged k seen d f late later]
  have cut : cutoff x stop p = cutoff k stop p := by
    have same (vs : List (Wire P)) : latest x stop p vs = latest k stop p vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => rw [latest,latest,ih]; rfl
    exact same _
  change evaluate x stop seen p = _
  unfold evaluate
  simp only [cut,checks]
  rw [TransferRun.noHindsight k _ seen d f late later,
    TransferContinuation.noHindsight k _ _ seen p d f late later]
  rfl

end Obligations.Audit.TransferMulti
