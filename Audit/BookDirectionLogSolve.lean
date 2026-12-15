import Audit.BookDirectionLogClear
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (mode : Reading)
    (prior : List (Posting K)) (a : Instruction K)
variable (as_ : List (Instruction K)) (ps qs : List (Posting K))

def settled :=
  as_.map Instruction.row = free cs ∧ conforms ls cs mode [] as_ ps ∧ Legal ls cs ps

def solve : Except Gap (List (Posting K)) :=
  if as_.map Instruction.row = free cs then
    match replay ls cs mode [] as_ with
    | .error e => .error e
    | .ok p => if BookRevisit.conflicts ls cs p = [] then .ok p else .error .account
  else .error .schedule

theorem solve_iff : solve ls cs mode as_ = .ok ps ↔ settled ls cs mode as_ ps := by
  unfold solve settled
  split
  · rename_i h
    rw [←replay_iff]
    cases eq : replay ls cs mode [] as_ with
    | error => simp
    | ok p =>
      have reg := registered _ _ _ _ _ _ ((replay_iff ..).mp eq)
      rw [h] at reg
      simp only [h,true_and,Except.ok.injEq]
      split
      · rename_i yes
        have law := (clear_iff _ _ _ reg).mp yes
        simp only [Except.ok.injEq]
        exact ⟨fun e => ⟨e,e ▸ law⟩,And.left⟩
      rename_i no
      simp
      intro e l
      subst ps
      exact no ((clear_iff _ _ _ reg).mpr l)
  rename_i h
  simp [h]

theorem unique (p : settled ls cs mode as_ ps) (q : settled ls cs mode as_ qs) : ps = qs :=
  Except.ok.inj (((solve_iff ..).mpr p).symm.trans ((solve_iff ..).mpr q))

end Obligations.Audit.BookDirectionLog
