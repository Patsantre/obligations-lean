import Audit.TransferAsOfProof

namespace Obligations.Audit.TransferReplay
open ClaimTransfer Priority TransferPriority TransferDelta TransferAsOf
open SeveralDebtors Consistency Composition
open Surety (Moment)
variable {P : Type} [DecidableEq P]

structure Case (P : Type) where
  contest : Contest P
  row : Wire P
  facts : ClaimFacts
  event : PersonalEvent

inductive Gap where
  | premature
  | account (why : Problem)
  | noAssignment
  | allocation (why : Problem)
  | noCompetingPayment
  | missingHistory
  | mismatch
  deriving DecidableEq

def make (k : Case P) (i : TransferRisk.History P) (n : Nat) : TransferCommon.History P :=
  ⟨k.contest,k.row,i,n,k.facts,k.event⟩

def replay (k : Case P) (seen : Moment) : Except Gap (TransferCommon.History P) :=
  let c := k.contest
  let t := k.row.time
  if seen.before t then .error .premature else
  match position c t seen with
  | .error e => .error (.account e)
  | .ok none => .error .noAssignment
  | .ok (some p) =>
    match risk c k.row t seen with
    | .error e => .error (.allocation e)
    | .ok none => .error .noCompetingPayment
    | .ok (some _) =>
      match history c k.row seen with
      | none => .error .missingHistory
      | some i =>
        let h := make k i p.assigned
        if test h t seen then .ok h else .error .mismatch

def represents (k : Case P) (h : TransferCommon.History P) :=
  h = make k h.input h.due

theorem replay_iff (k : Case P) (seen : Moment) (h : TransferCommon.History P) :
    replay k seen = .ok h ↔ represents k h ∧ valid ⟨h,k.row.time,seen,()⟩ := by
  constructor
  · intro got
    unfold replay at got
    dsimp only at got
    split at got
    · contradiction
    split at got <;> try contradiction
    split at got <;> try contradiction
    split at got <;> try contradiction
    split at got
    · rename_i yes
      cases got
      exact ⟨rfl,(TransferAsOf.test_iff ..).mp yes⟩
    contradiction
  rintro ⟨same,ok⟩
  have yes := (TransferAsOf.test_iff ..).mpr ok
  obtain ⟨p,x,ord,_,_,_,_,src,_,pos,_,n,_,_,r,_⟩ := ok
  have contest : h.contest = k.contest := congrArg TransferCommon.History.contest same
  have row : h.row = k.row := congrArg TransferCommon.History.row same
  change position h.contest k.row.time seen = .ok (some p) at pos
  change risk h.contest h.row k.row.time seen = .ok (some x) at r
  change history h.contest h.row seen = some h.input at src
  rw [contest,row] at r src
  rw [contest] at pos
  change p.assigned = h.due at n
  change seen.before k.row.time = false at ord
  simp only [replay,ord,Bool.false_eq_true,if_false,pos,r,src,n,← (show h = make k h.input h.due from same),yes,if_true]

def outcome (k : Case P) (seen : Moment) (o : TransferCommon.Outcome P) :=
  ∃ h, represents k h ∧ Witness (TransferAsOf.model P) ⟨h,k.row.time,seen,()⟩ o

theorem recover (k : Case P) (seen : Moment) (h : TransferCommon.History P)
    (o : TransferCommon.Outcome P) (src : represents k h)
    (w : Witness (TransferAsOf.model P) ⟨h,k.row.time,seen,()⟩ o) : replay k seen = .ok h := by
  obtain ⟨p,good,_⟩ := w.1.1
  exact (replay_iff ..).mpr ⟨src,p,o.risk,good⟩

theorem one (k : Case P) (seen : Moment) (x y : TransferCommon.Outcome P)
    (u : outcome k seen x) (v : outcome k seen y) : x = y := by
  obtain ⟨h,s,w⟩ := u
  obtain ⟨j,t,z⟩ := v
  have eq := Except.ok.inj ((recover _ _ _ _ s w).symm.trans (recover _ _ _ _ t z))
  subst j
  exact TransferAsOf.unique _ _ _ w.1.1 z.1.1

theorem exact (k : Case P) (seen : Moment) :
    (∃ h, replay k seen = .ok h) ↔
      ∃ o, outcome k seen o ∧ ∀ y, outcome k seen y → y = o := by
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨src,ok⟩ := (replay_iff ..).mp e
    obtain ⟨o,w⟩ := TransferAsOf.joint P _ ok
    have result : outcome k seen o := ⟨h,src,w⟩
    exact ⟨o,result,fun y proof => one _ _ _ _ proof result⟩
  rintro ⟨o,⟨h,s,w⟩,_⟩
  exact ⟨h,recover _ _ _ _ s w⟩

end Obligations.Audit.TransferReplay
