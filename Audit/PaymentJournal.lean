import Audit.PaymentCreditWindow

namespace Obligations.Audit.PaymentJournal
open Delay Discharge PaymentCreditWindow
open Surety (Moment)
open Subsidiary (Portion)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (h : Case String P) (p : Portion) (cut seen : Moment)

theorem loop (f : Moment → List Entry → Except (Issue String) (ForInStep (List Entry)))
    (xs : List Moment) (ys zs : List Entry)
    (step : ∀ t rows y, f t rows = .ok y → y = .yield (post h p cut seen rows t))
    (run : List.forIn.loop f xs ys = .ok zs) :
    zs = xs.foldl (post h p cut seen) ys := by
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons t xs ih =>
    rw [List.forIn.loop] at run
    obtain ⟨y,hstep,rest⟩ := (LedgerInsert.seq ..).mp run
    cases step t ys y hstep
    exact ih _ rest

set_option maxHeartbeats 1200000 in
theorem exact (b : Book String P) (k : Target String P) (scope : Extent)
    (d : Duty String P) (rows : List Entry) (found : b.findDuty k = .ok d)
    (range : d.range scope = .ok p) (read : b.history k cut seen = .ok h)
    (ok : valid h p cut seen) (run : b.performanceCredits k scope cut seen = .ok rows) :
    rows = (times h).foldl (post h p cut seen) [] := by
  simp only [Book.performanceCredits,found,range,read,LedgerPacts.okStep,ForIn.forIn,
    List.forIn,LedgerRow.pureStep,LedgerRow.fail] at run
  obtain ⟨last,hloop,tail⟩ := (LedgerInsert.seq ..).mp run
  cases tail
  refine loop h p cut seen _ _ _ _ ?_ hloop
  intro t acc y step
  rcases LedgerRow.choose _ _ step with ⟨later,skip⟩|⟨reached,go⟩
  · cases skip; simp [post,later]
  have le := Bool.eq_false_iff.mpr reached
  rcases LedgerRow.choose _ _ go with ⟨_,bad⟩|⟨opened,next⟩
  · contradiction
  have start := Bool.eq_false_iff.mpr opened
  have equal : (if t == h.schedule.opens then pure (p.hi-p.lo) else
      (h.position p t seen .beforeEvent).map (·.outstanding)) = .ok (prior h p seen t) := by
    rcases LedgerRow.choose _ _ next with ⟨eq,_⟩|⟨ne,runBefore⟩
    · simp [eq,prior,pure,Except.pure]
    obtain ⟨n,readBefore,_⟩ := (LedgerInsert.seq ..).mp runBefore
    rw [if_neg ne]
    have hn := PaymentCreditWindow.before h p cut seen t ok le start n (by rw [if_neg ne]; exact readBefore)
    rw [← hn]
    exact readBefore
  unfold post credit basis
  rw [if_neg reached]
  rcases LedgerRow.choose _ _ next with ⟨eq,act⟩|⟨ne,runBefore⟩
  case' inl.intro =>
    have prev : p.hi-p.lo = prior h p seen t := by simp [prior,eq]
    rw [prev] at act
  case' inr.intro =>
    obtain ⟨n,readBefore,act⟩ := (LedgerInsert.seq ..).mp runBefore
    rw [if_neg ne] at equal
    cases Except.ok.inj (readBefore.symm.trans equal)
  all_goals
    obtain ⟨v,hv,rest⟩ := (LedgerInsert.seq ..).mp act
    have final := PaymentCreditWindow.after h p cut seen t ok le start v hv
    simp only [ok.1,List.any_nil,Bool.or_false,final] at rest
    rcases LedgerRow.choose _ _ rest with ⟨tie,both⟩|⟨alone,single⟩
    · change tied h t = true at tie
      rw [if_pos tie]
      obtain ⟨cash,_,second⟩ := (LedgerInsert.seq ..).mp both
      obtain ⟨other,readOther,test⟩ := (LedgerInsert.seq ..).mp second
      rcases LedgerRow.choose _ _ test with ⟨_,bad⟩|⟨same,finish⟩
      · contradiction
      simp only [ok.2.2.1,List.filter] at readOther
      have validOther : valid (others h t) p cut seen := ok
      have out := PaymentCreditWindow.after (others h t) p cut seen t validOther le start other
        (by rw [← ok.2.2.1] at readOther; simp only [others,ok.1]; exact readOther)
      simp [out] at same
      rw [same] at finish
      split at finish <;> rename_i hh <;> simp only [hh,if_true,if_false] <;> cases finish <;> rfl
    · change ¬ tied h t = true at alone
      rw [if_neg alone]
      split at single <;> rename_i hh <;> simp only [hh,if_true,if_false] <;> cases single <;> rfl

end Obligations.Audit.PaymentJournal
