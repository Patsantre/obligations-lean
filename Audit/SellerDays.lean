import Audit.FundedJoint
import Audit.EpisodeSearch

namespace Obligations.Audit.SellerDays
open ClaimTransfer Bargain Consistency RecipientPayment PaymentAllocation FundedSeries
open ThirdPartyReceipt FundedApplications EpisodeSource
open Surety (Moment)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (xs : Input K P)

def openingDay := (effective (receipt h r)).day
abbrev Day := {n : Nat // openingDay h r ≤ n ∧ n ≤ r.through.day}

def times := (r.payments.map Entry.time) ++ (r.later.map fun p => p.proposal.move.effective)

def cutoff (j : Day h r) : Moment :=
  if j.val = r.through.day then r.through else
  ⟨j.val,(times r).foldr (fun stamp m => max stamp.withinDay m) 0⟩

theorem included (j : Day h r) (stamp : Moment) (m : stamp ∈ times r) (same : stamp.day = j.val)
    (visible : r.through.before stamp = false) :
    (cutoff h r j).before stamp = false := by
  have bound : stamp.withinDay ≤ (times r).foldr (fun t m => max t.withinDay m) 0 := by
    generalize times r = ts at m ⊢
    induction ts with
    | nil => cases m
    | cons x rest ih =>
      rw [List.foldr_cons]
      cases m with
      | head => exact Nat.le_max_left ..
      | tail _ mem => exact Nat.le_trans (ih mem) (Nat.le_max_right ..)
  by_cases last : j.val = r.through.day
  · simpa only [cutoff,if_pos last] using visible
  simp [cutoff,last,Moment.before,same,Nat.not_lt_of_le bound]

def input : Assessment (Input K P) Unit := ⟨xs,r.through,r.through,()⟩
def principal := FundedApplications.model h r ev (cutoff h r)
abbrev Report := Result h r (Day h r)

theorem paid (ok : Ready h r) : openingDay h r ≤ r.through.day :=
  ThirdPartyReceipt.reached (receipt h r) ((ThirdPartyTitle.positive_iff _).mp ok.2.2.2).1.2

def last (ok : Ready h r) : Day h r := ⟨r.through.day,paid h r ok,Nat.le_refl _⟩

theorem endTime (ok : Ready h r) : cutoff h r (last h r ok) = r.through := by
  simp [cutoff,last]

def raw (j : Day h r) : Option Nat :=
  (TurnoverCalendar.ledger (book h r) xs (cutoff h r j)).toOption.map
    (fun z => z.account.retained)

def previous (balances : Day h r → Option Nat) (n : Nat) : Option Nat :=
  if n = 0 ∨ r.through.day < n then none
  else if ok : openingDay h r ≤ n-1 ∧ n-1 ≤ r.through.day then balances ⟨n-1,ok⟩
  else some (initial (receipt h r)).principal

def breach (balances : Day h r → Option Nat) (n : Nat) : Option Nat := do
  let amount ← previous h r balances n
  if (s.contract t.contract).dueDay < n ∧ 0 < amount then some amount else none

def observed (o : Report h r) (j : Day h r) := some (o.views j).state.account.retained

theorem exact (o : Report h r)
    (w : Composition.Witness (principal h r ev) (input r xs) o) :
    raw h r xs = observed h r o := by
  obtain ⟨⟨_,_,all⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
  apply funext
  intro j
  have read : TurnoverCalendar.ledger (book h r) xs (cutoff h r j) = .ok (o.views j).state :=
    (all j).2.1
  unfold raw
  rw [read]; rfl

theorem opening (n : Nat) (valid : 0 < n) (before : n ≤ openingDay h r)
    (known : n ≤ r.through.day) :
    previous h r (raw h r xs) n = some (initial (receipt h r)).principal := by
  unfold previous
  split <;> first | omega | skip
  split <;> first | omega | rfl

theorem after (j : Day h r) (prior : j.val < r.through.day) (o : Report h r)
    (w : Composition.Witness (principal h r ev) (input r xs) o) :
    previous h r (raw h r xs) (j.val+1) = some (o.views j).state.account.retained := by
  rw [exact h r ev xs o w]
  have low := j.property.1
  have high := j.property.2
  simp [previous,observed,low,high,show ¬r.through.day < j.val+1 from by omega]

def install (d : Source K P) (balances : Day h r → Option Nat) : Source K P :=
  let amount := breach h r balances
  {d with
    tariff := {d.tariff with incident := {d.tariff.incident with breachOn := amount}}
    interest := {d.interest with account := {d.interest.account with
      incident := {d.interest.account.incident with breachOn := amount}}}}

def source (d : Source K P) := install h r d (raw h r xs)

theorem one_base (d : Source K P) (o : Report h r)
    (w : Composition.Witness (principal h r ev) (input r xs) o) (q : AwardArchive.Request) :
    let b := breach h r (observed h r o)
    (tariff (source h r xs d) q).incident.breachOn = b ∧
    (interest (source h r xs d) q).account.incident.breachOn = b := by
  unfold source
  rw [exact h r ev xs o w]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.SellerDays
