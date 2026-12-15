import Audit.TransferSharesProof

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
open LedgerGrid (State Cursor move)
variable (k : Case P) (seen : Moment) (g : Title P) (choose : Allocation)
variable (c : LedgerOf P)

def marked (v : Wire P) := !(entries k seen v).isEmpty

theorem coverage (vs : List (Wire P)) (cur : Cursor c) (a : State c) (xs : List EntryResult)
    (ok : replayRows k seen g choose c vs cur = .ok (a,xs)) :
    xs.map EntryResult.id = (vs.filter (marked k seen)).map Entry.id ∧
    (xs = [] → SeriesOpening.resumeFrom c cur.fst vs cur.snd = .ok a) := by
  induction vs generalizing cur xs with
  | nil =>
    rw [replayRows] at ok
    split at ok <;> try contradiction
    rename_i z act
    cases ok
    exact ⟨rfl,fun _ => by simp [SeriesOpening.resumeFrom,List.forIn.loop,pure,Except.pure,
      bind,Except.bind,act]⟩
  | cons v vs ih =>
    rw [replayRows] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i s moves
    split at ok <;> try contradiction
    rename_i z opt step
    split at ok <;> try contradiction
    rename_i last tail rest
    cases ok
    obtain ⟨ids,replay⟩ := ih _ _ rest
    cases opt with
    | none =>
      obtain ⟨empty,postedOld⟩ := normal _ _ _ _ _ _ _ _ step
      refine ⟨by simp [prepend,List.filter,marked,empty,ids,List.isEmpty],?_⟩
      intro h
      have base := replay h
      unfold SeriesOpening.resumeFrom at base ⊢
      rw [List.forIn.loop]
      simp only [LedgerGrid.process,moves,postedOld,bind,Except.bind,pure,Except.pure]
      exact base
    | some row =>
      obtain ⟨ne,id,_⟩ := posted _ _ _ _ _ _ _ _ _ step
      have yes : marked k seen v = true := by
        unfold marked
        cases e : entries k seen v with
        | nil => exact False.elim (ne e)
        | cons => rfl
      simp [prepend,List.filter,yes,id,ids]

theorem settled (stop : Moment) (a : State c) (xs : List EntryResult)
    (ok : settle k seen g choose c stop = .ok (a,xs)) :
    (∃ vs, c.base.paymentRows stop = .ok vs ∧ PaymentPrefix.sorted vs ∧
      xs.map EntryResult.id = (vs.filter (marked k seen)).map Entry.id) ∧
    (xs = [] → c.atTime stop = .ok a) := by
  unfold settle at ok
  split at ok <;> try contradiction
  rename_i ms moves
  split at ok <;> try contradiction
  rename_i vs rows
  obtain ⟨ids,plain⟩ := coverage _ _ _ _ _ _ _ _ _ ok
  refine ⟨⟨vs,rows,VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial
    PaymentPrefix.insert _ _ rows,ids⟩,?_⟩
  intro h
  rw [LedgerGrid.eq_compute,LedgerGrid.compute,moves,rows]
  exact plain h

end Obligations.Audit.TransferShares
