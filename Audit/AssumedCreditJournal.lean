import Obligations.AssumedPerformance
import Obligations.Delay

namespace Obligations.Audit.AssumedCreditJournal
open DebtAssumption PluralObligation
open Surety (Moment)
open ClaimTransfer (Entry)

def accounted (s : Running K P face) :=
  s.credited.foldr (fun row total => row.2 + total) 0 + s.account.remaining = face

private theorem next (s : Running K P face) (valid : accounted s) (i : Fin 2) (units : Nat) (t : Moment) :
    let amount := s.account.creditable i units
    let dates := if amount > 0 then (t,amount) :: s.credited else s.credited
    dates.foldr (fun row total => row.2 + total) 0 + (s.account.post i units).remaining = face := by
  dsimp only
  have kept := s.account.conserved i units
  unfold accounted at valid
  split <;> (try simp only [List.foldr]) <;> omega

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem post_preserves (source : Source K P I) (r : Ref K P) (capacity : K → Option (Capacity K P))
    (s out : Running K P source.claim.quantity) (d : Decision) (key : K) (t : Moment)
    (x : Receipt K P I) (valid : accounted s) (ok : source.post r capacity s d key t x = .ok out) :
    accounted out := by
  have keep := next s valid (if x.payer == r.incoming then 1 else 0) x.units t
  unfold Source.post at ok
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  repeat' first | contradiction | (cases ok; exact keep) | split at ok
  all_goals cases ok; unfold accounted; simpa (config := {zeta := true}) only [*,if_pos,if_neg,if_false,if_true] using keep

private theorem visit (step : α → β → Except ε (ForInStep β)) (inv : β → Prop)
    (preserves : ∀ row s, inv s → ∀ result, step row s = .ok result →
      match result with | .yield t | .done t => inv t)
    (rows : List α) (s t : β) (initial : inv s) (ok : forIn rows s step = .ok t) : inv t := by
  change List.forIn.loop step rows s = .ok t at ok
  induction rows generalizing s with
  | nil => cases ok; exact initial
  | cons row rest ih =>
    rw [List.forIn.loop] at ok
    cases eq : step row s with
    | error e => simp [eq,bind,Except.bind] at ok
    | ok result =>
      have valid := preserves row s initial result eq
      cases result with
      | done last => simp [eq,bind,Except.bind,pure,Except.pure] at ok; exact ok ▸ valid
      | yield last => exact ih last valid (by simpa [eq,bind,Except.bind] using ok)

theorem run_accounted (source : Source K P I) (r : Ref K P) (journal : List (Entry K (Posting K P I)))
    (capacity : K → Option (Capacity K P)) (decideAt : Moment → Except Problem Decision) (cut : Moment)
    (s : Running K P source.claim.quantity) (d : Decision)
    (ok : source.run r journal capacity decideAt cut = .ok (s,d)) : accounted s := by
  unfold Source.run at ok
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  cases ok
  apply visit _ accounted _ _ _ _ _ (by assumption)
  · intro row st valid result eq
    repeat' first | contradiction | split at eq
    all_goals cases eq
    all_goals first | exact valid | apply post_preserves <;> assumption
  · simp [accounted,Account.start,Account.remaining,Account.received]

theorem atTime_accounted (f : DebtAssumption.File K P I) (cut known : Moment)
    (s : Running K P f.debt.claim.quantity) (d : Decision) (ok : f.atTime cut known = .ok (s,d)) :
    accounted s := by
  unfold File.atTime at ok
  simp only [bind,Except.bind] at ok
  split at ok <;> first | contradiction | exact run_accounted _ _ _ _ _ _ _ _ ok

/-- Хронологическая ведомость, которую получает график денежного долга. -/
def entries (s : Running K P face) : List Delay.Entry :=
  s.credited.reverse.map fun (stamp,amount) => ⟨stamp,amount⟩

private theorem entry_sum (rows : List (Moment × Nat)) :
    ((rows.reverse.map fun r => Delay.Entry.mk r.1 r.2).foldr (fun e n => e.amount+n) 0) =
      rows.foldr (fun r n => r.2+n) 0 := by
  have shift (xs : List Delay.Entry) (k : Nat) :
      xs.foldr (fun e n => e.amount+n) k = k + xs.foldr (fun e n => e.amount+n) 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.foldr,ih]; omega
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.foldr_append,List.foldr,Nat.add_zero]
    rw [shift,ih]

theorem exported_balance (f : DebtAssumption.File K P I) (cut known : Moment)
    (s : Running K P f.debt.claim.quantity) (d : Decision) (ok : f.atTime cut known = .ok (s,d)) :
    (entries s).foldr (fun e n => e.amount+n) 0 + s.account.remaining = f.debt.claim.quantity := by
  unfold entries
  rw [entry_sum]
  exact atTime_accounted f cut known s d ok

end Obligations.Audit.AssumedCreditJournal
