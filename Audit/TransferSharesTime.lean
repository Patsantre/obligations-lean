import Audit.TransferSharesAudit

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
open LedgerGrid (State Cursor move)
variable (k : Case P) (seen : Moment) (g : Title P) (choose : Allocation)
variable (c : LedgerOf P)

open TransferArchive (add material record)

theorem noHindsight (stop : Moment) (p : Plan P)
    (d : List (DebtorFinding String P)) (f : List (Knowledge String P))
    (late : ∀ a ∈ d, seen.before a.knownOn = true)
    (later : ∀ a ∈ f, seen.before a.provedOn = true) :
    assess (add k d f) seen choose stop p = assess k seen choose stop p := by
  let x := add k d f
  have same := TransferArchive.material_unchanged k seen d f late later
  have postings (g : Title P) (c : LedgerOf P) (v : Wire P) (s : State c) :
      post x seen g choose c v s = post k seen g choose c v s := by
    have facts : entries x seen v = entries k seen v := by
      unfold entries
      dsimp only [x]
      rw [same]
    unfold post basis
    rw [facts]
    rfl
  have loop (g : Title P) (c : LedgerOf P) (vs : List (Wire P)) (cur : Cursor c) :
      replayRows x seen g choose c vs cur = replayRows k seen g choose c vs cur := by
    induction vs generalizing cur with
    | nil => rw [replayRows,replayRows]
    | cons v vs ih =>
      rw [replayRows,replayRows]
      simp only [postings,ih]
  have endEq (g : Title P) (c : LedgerOf P) :
      settle x seen g choose c stop = settle k seen g choose c stop := by
    simp only [settle,loop]
  have checkEq : TransferMulti.check x seen = TransferMulti.check k seen := by
    funext v
    have recEq : record (TransferMulti.file x v) seen = record (TransferMulti.file k v) seen :=
      TransferArchive.noHindsight (TransferMulti.file k v) seen d f late later
    unfold TransferMulti.check TransferMulti.named
    rw [recEq]
    dsimp only [x]
    rw [same]
  have cut : TransferMulti.cutoff x stop p = TransferMulti.cutoff k stop p := by
    have aux (vs : List (Wire P)) : TransferMulti.latest x stop p vs =
        TransferMulti.latest k stop p vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => rw [TransferMulti.latest,TransferMulti.latest,ih]; rfl
    exact aux _
  change assess x seen choose stop p = _
  unfold assess
  rw [cut]
  simp only [checkEq,endEq]
  rw [TransferRun.noHindsight k _ seen d f late later]
  have ws (b : Book P) : TransferMulti.wires x b = TransferMulti.wires k b := rfl
  have rawEq : raw x.contest stop = raw k.contest stop := rfl
  have act (b : Book P) : settle k seen b.title choose (chain x (TransferMulti.cutoff k stop p) b p) stop =
      settle k seen b.title choose (chain k (TransferMulti.cutoff k stop p) b p) stop := rfl
  cases archive k (TransferMulti.cutoff k stop p) seen <;> try rfl
  rename_i b
  simp only [ws,rawEq,act]
  cases (TransferMulti.wires k b).find? (fun v => !TransferMulti.check k seen v) <;> try rfl
  cases raw k.contest stop <;> try rfl
  cases settle k seen b.title choose (chain k (TransferMulti.cutoff k stop p) b p) stop <;> rfl

end Obligations.Audit.TransferShares
