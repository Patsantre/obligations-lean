import Audit.BookClaimHistoryModel
namespace Obligations.Audit.BookClaimCredits
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)

def ready (c : Hist) (side : Side) (t : Moment) (e : Event) :=
  e.ref = c.schedule.ref ∧ e.part.lo ≤ e.part.hi ∧ e.part.hi ≤ c.schedule.units ∧
  c.ends.any (fun y => y.ref == e.ref && y.id == e.id && side.reached t y.when && y != e) = false ∧
  e.established.atTime (day 20) = some true

def prior (s : Side) (t : Moment) (xs : List Event) :=
  xs.filter (fun e => s.reached t e.when)

theorem extract (c : Hist) (t : Moment) (side : Side) (xs acc : List Event)
    (ok : ∀ e ∈ xs, ready c side t e)
    (all : ∀ e ∈ c.ends, c.confirmedAt t (day 20) side e → e ∈ xs ∨ e ∈ acc) :
    ∃ v, c.classifyEnds t (day 20) side xs acc [] all = .ok v ∧
      v.val = ((prior side t xs).reverse ++ acc,[]) := by
  induction xs generalizing acc with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨a,b,d,f,h⟩ := ok e (.head _)
    have no : (e.ref != c.schedule.ref) = false := by simp [a]
    have rng : (decide (e.part.hi < e.part.lo) || decide (e.part.hi > c.schedule.units)) = false :=
      by simp [Nat.not_lt.mpr b,Nat.not_lt.mpr d]
    have rest := fun y m => ok y (List.mem_cons_of_mem e m)
    cases reached : side.reached t e.when <;> rw [Case.classifyEnds]
    · simp only [no,reached,Bool.not_false,Bool.false_or,dif_pos,prior,List.filter_cons,
        Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
      have skip : ∀ x ∈ c.ends, c.confirmedAt t (day 20) side x → x ∈ es ∨ x ∈ acc := by
        intro x mem yes
        rcases all x mem yes with next | old
        · rcases List.mem_cons.mp next with rfl | tail
          · rw [yes.2.1] at reached; contradiction
          · exact .inl tail
        · exact .inr old
      obtain ⟨v,eq,z⟩ := ih acc rest skip
      rw [eq]
      exact ⟨_,rfl,z⟩
    · simp only [no,reached,Bool.not_true,Bool.false_or,rng,f,Bool.false_eq_true,if_false,
        dif_neg,not_false_eq_true,bind,Except.bind,pure,Except.pure,prior,List.filter_cons,if_true,
        List.reverse_cons,List.append_assoc,List.singleton_append]
      split <;> rename_i eq <;> rw [h] at eq <;> try contradiction
      apply ih _ rest

end Obligations.Audit.BookClaimCredits
