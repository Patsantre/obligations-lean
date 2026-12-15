import Audit.BookClaimHistory
namespace Obligations.Audit.BookClaimHistoryRun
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

def next (c : Hist) (x : Row) (p : Portion) : Hist :=
  {c with ends := event c x p :: c.ends}

inductive Path (d : D) (key : Key) (rs : List Row) : Hist → List Row → Hist → Prop where
  | nil (c : Hist) : Path d key rs c [] c
  | cons {id : String} {t : Nat} {p : Portion} {c out : Hist} {xs : List Row}
      (clear : fresh rs (item key id t p)) (old : unused c id)
      (range : d.range (.part p) = .ok p)
      (start : (day t).before c.schedule.opens = false)
      (seen : (day 20).before (day t) = false)
      (tail : Path d key rs (next c (item key id t p) p) xs out) :
      Path d key rs c (item key id t p :: xs) out

variable (d : D) (b : Ledger) (key : Key) (rs : List Row)

theorem run (clean : b.proofs = []) (selected : List Row)
    (c out : Hist) (xs : List Row) (path : Path d key rs c xs out)
    (paid : c.schedule.paid = [])
    (s : HistoryFrom d.case (day 20)) (eq : s.val = c)
    (all : ∀ x ∈ selected, x ∈ xs ∨ x.confirmedIn d key (day 20) s.val) :
    ∃ v, d.readRows b key (day 20) rs selected xs s all = .ok v ∧ v.val.val = out := by
  induction path generalizing s with
  | nil => exact ⟨_,rfl,eq⟩
  | @cons id t p c out xs clear old range start seen tail ih =>
    subst c
    have same := congrArg (fun c : Hist => c.schedule.ref) s.property.2
    obtain ⟨a,h,v⟩ := step d b key rs s.val same id t p clear old range start seen clean paid
    rw [Duty.readRows]
    simp only [h,bind,Except.bind]
    apply ih paid (s.compose a.val) v

def pick (cut : Nat) := b.records.filter (fun x => x.target == key && !(day cut).before x.when)

def finish (c : Hist) (cut : Nat) : Hist :=
  {c with schedule := {c.schedule with completeThrough := day cut}}

theorem history (cut : Nat) (out : Hist)
    (found : b.findDuty key = .ok d)
    (early : (day 20).before (day cut) = false)
    (complete : d.case.schedule.completeThrough.before (day cut) = false)
    (clean : b.proofs = []) (paid : d.case.schedule.paid = []) (pacts : b.pacts = [])
    (picked : pick b key cut = rs)
    (path : Path d key rs d.case rs.eraseDups out) :
    b.history key (day cut) (day 20) = .ok (finish out cut) := by
  subst rs
  obtain ⟨v,h,rfl⟩ := run d b key _ clean _ _ out _ path paid (HistoryFrom.start _ _) rfl
    (fun _ m => .inl m)
  unfold pick at h
  simp only [Book.history,found,Duty.readHistory,Duty.readRecordedHistory,early,complete,
    Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure,h,pacts]
  rfl

end Obligations.Audit.BookClaimHistoryRun
