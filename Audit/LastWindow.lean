import Audit.Timeline
import Audit.IdentityPeak

namespace Obligations.Audit.LastWindow
open ClaimTransfer SeriesOpening LedgerGrid GrantBound
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

theorem partitionRows {K E : Type} (rs : List (Entry K E)) (d : Moment)
    (sorted : PaymentPrefix.sorted rs) :
    rs.filter (fun r => r.time.before d) ++ rs.filter (fun r => !r.time.before d) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [PaymentPrefix.sorted] at sorted
    cases h : r.time.before d with
    | true => simp [List.filter,h,ih sorted.2]
    | false =>
      have no (x) (m : x ∈ rs) : x.time.before d = false := by
        cases e : x.time.before d
        · rfl
        exact False.elim (Bool.false_ne_true (h.symm.trans (PaymentPrefix.earlier _ _ _ (sorted.1 x m) e)))
      have empty : rs.filter (fun x => x.time.before d) = [] := by
        cases e : rs.filter (fun x => x.time.before d) with
        | nil => rfl
        | cons a as =>
          have m : a ∈ rs.filter (fun x => x.time.before d) := by rw [e]; exact .head _
          obtain ⟨mem,yes⟩ := List.mem_filter.mp m
          exact False.elim (Bool.false_ne_true ((no a mem).symm.trans yes))
      have all := ih sorted.2
      rw [empty,List.nil_append] at all
      simp [List.filter,h,empty,all]

variable (price : Denominated P I) (cut d : Moment)
theorem prior (xs ys : List (Row String P I)) (le : cut.before d = false)
    (short : (before price d).base.paymentRows d = .ok xs)
    (long : price.chain.base.paymentRows cut = .ok ys) :
    ys.filter (fun r => r.time.before d) = xs := by
  refine OpeningRows.unique _ _ (OpeningRows.filtered _ _ (VisiblePayments.preserves _ _ _ _
    PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ long))
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ short) ?_
  intro r
  rw [List.mem_filter,VisiblePayments.exact _ _ _ _ _ _ long,VisiblePayments.exact _ _ _ _ _ _ short]
  simp only [before,VisiblePayments.visible,List.mem_filter]
  constructor
  · rintro ⟨⟨m,eq,_,after⟩,lt⟩
    exact ⟨⟨m,lt⟩,eq,by simp [Moment.before] at lt ⊢; omega,after⟩
  rintro ⟨⟨m,lt⟩,eq,_,after⟩
  exact ⟨⟨m,eq,by simp [Moment.before] at le lt ⊢; omega,after⟩,lt⟩

set_option maxHeartbeats 800000
theorem connect (ps : List (NextTransfer String P)) (s b : State price.chain)
    (le : cut.before d = false) (same : price.chain.movesThrough d = .ok ps)
    (full : price.chain.movesThrough cut = .ok ps)
    (short : (before price d).atTime d = .ok s) (long : price.chain.atTime cut = .ok b) :
    b.stages = s.stages ∧ AccountFlow.Paid s.account b.account := by
  rw [eq_compute] at short long
  unfold compute at short long
  have moveEq : (before price d).movesThrough d = .ok ps := same
  rw [moveEq,FileFlow.ok_bind] at short
  rw [full,FileFlow.ok_bind] at long
  obtain ⟨xs,hx,rx⟩ := (FileFlow.bind_ok ..).mp short
  obtain ⟨ys,hy,ry⟩ := (FileFlow.bind_ok ..).mp long
  have small : resumeFrom price.chain ps xs (start price.chain) = .ok s := rx
  let tail := ys.filter (fun r => !r.time.before d)
  have joined : xs ++ tail = ys := by
    rw [← prior price cut d xs ys le hx hy]
    exact partitionRows _ _ (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hy)
  have left (p) (m : p ∈ ps) (r) (n : r ∈ tail) : r.time.before p.proposal.move.effective = false := by
    have lt := (List.mem_filter.mp n).2
    have vis := MoveDates.visible price.chain d ps same p m
    simp [Moment.before] at vis lt ⊢
    omega
  have join := Timeline.joinRuns price.chain ps [] xs tail (start price.chain) left (by simp)
  rw [List.append_nil,joined,small,FileFlow.ok_bind] at join
  change resumeFrom price.chain ps ys (start price.chain) = .ok b at ry
  rw [join] at ry
  unfold resumeFrom at ry
  obtain ⟨cur,pay,z⟩ := (FileFlow.bind_ok ..).mp ry
  obtain ⟨_,moves,e⟩ := (FileFlow.bind_ok ..).mp z
  cases e
  obtain ⟨empty,_,last⟩ := PaidBefore.replayRows price.chain _ [] s cur (fun _ _ => rfl) pay
  rw [empty] at moves
  have out : cur.snd = b := Except.ok.inj moves
  exact SplitRun.replay price.chain tail s b (out ▸ last)

def stable := ∀ ps, price.chain.movesThrough cut = .ok ps →
  ∀ last, ps.getLast? = some last → price.chain.movesThrough last.proposal.move.effective = .ok ps

theorem reconcile (s b : State price.chain) (aligned : stable price cut)
    (short : price.chain.lastMoveState cut = .ok s) (long : price.chain.atTime cut = .ok b)
    (nonempty : s.stages ≠ []) : b.stages = s.stages ∧ AccountFlow.Paid s.account b.account := by
  unfold Series.lastMoveState at short
  obtain ⟨ps,h,u⟩ := (FileFlow.bind_ok ..).mp short
  split at u
  · rename_i last e
    exact connect price cut _ ps s b (MoveDates.visible _ _ _ h _ (MoveDates.lastMember e))
      (aligned ps h last e) h u long
  cases u
  exact False.elim (nonempty rfl)

theorem identity (g : GrantedPart) (xs : List PricePoint) (b : State price.chain)
    (aligned : stable price cut) (grant : price.grant cut = .ok (some g))
    (obs : price.observations cut (some g) = .ok xs) (long : price.chain.atTime cut = .ok b) :
    PriceMaxima.peak cut .identity xs = b.account.byIdentity ∧
      (0 < b.account.byIdentity → b.account.holderBalance = 0) := by
  obtain ⟨s,h,amt,closed⟩ := IdentityPeak.exactAmount price cut g xs grant obs
  obtain ⟨first,tail,_,transfers,_⟩ := origin price cut g grant
  have ne : s.stages ≠ [] := by
    intro empty
    simp [Series.transfersAt,h,empty,bind,Except.bind,pure,Except.pure] at transfers
  have paid := (reconcile price cut s b aligned h long ne).2
  rw [paid.2.2]
  exact ⟨amt,fun pos => Nat.eq_zero_of_le_zero (Nat.le_trans paid.1 (Nat.le_of_eq (closed pos)))⟩

end Obligations.Audit.LastWindow
