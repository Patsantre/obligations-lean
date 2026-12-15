import Audit.TransferSharesJointProof

namespace Obligations.Audit.TransferSharesJoint
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferShares
open TransferContinuation (Plan Result chain)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

open LedgerGrid (State Cursor move)
variable (h : History P)

def accepted := assess h.src h.seen h.choice h.stop h.plan = .ok h.book

theorem normalized (ok : accepted h) :
    ∃ vs, (series h).base.paymentRows h.stop = .ok vs ∧
      PaymentPrefix.sorted vs ∧ rows h = vs.filter (marked h.src h.seen) ∧
      h.book.disputed.map EntryResult.id = (rows h).map Entry.id := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,_⟩ := (TransferShares.exact ..).mp ok
  obtain ⟨⟨vs,got,sorted,ids⟩,_⟩ := settled _ _ _ _ _ _ _ _ s
  change (series h).base.paymentRows h.stop = .ok vs at got
  have eq : rows h = vs.filter (marked h.src h.seen) := by rw [rows,got]; rfl
  exact ⟨vs,got,sorted,eq,by rw [eq]; exact ids⟩

theorem membership (ok : accepted h) (v : Wire P) :
    v ∈ rows h ↔ v ∈ h.src.contest.original ∧ eligible h v = true := by
  obtain ⟨vs,got,_,eq,_⟩ := normalized h ok
  rw [eq,List.mem_filter,VisiblePayments.exact _ _ _ _ _ _ got v]
  simp [VisiblePayments.visible,series,chain,eligible,and_assoc,and_comm,and_left_comm]

def aligned (v : Wire P) (r : EntryResult) :=
  v.id = r.id ∧ (cash v).quantity = r.paid ∧ r.recognized ≤ r.paid ∧
  r.seller + r.buyer ≤ r.recognized ∧
  (race h.src.contest).atTime v.time h.seen =
    .ok ⟨some h.book.prior.title,(input h v).laterGrants⟩ ∧
  ∀ f ∈ entries h.src h.seen v,
    matchesFinding h.book.prior.title (input h v).laterGrants v r.recognized f = true

theorem align (v : Wire P) (s z : State (series h)) (r : EntryResult)
    (ok : post h.src h.seen h.book.prior.title h.choice (series h) v s = .ok (z,some r)) :
    aligned h v r := by
  obtain ⟨_,id,paid,cap,usedEq,_⟩ := posted _ _ _ _ _ _ _ _ _ ok
  have get : basis h.src h.seen h.book.prior.title (series h) v s = .ok (some r.recognized) := by
    unfold post at ok
    split at ok
    · contradiction
    · repeat' first | split at ok | cases ok
    rename_i n found
    split at ok <;> try contradiction
    unfold enact at ok
    cases ok
    exact found
  obtain ⟨_,_,rs,order,_,all⟩ := authorized _ _ _ _ _ _ _ get
  have eq : (input h v).laterGrants = rs := by simp [input,order,Except.toOption]
  unfold aligned
  rw [eq]
  exact ⟨id.symm,paid.symm,cap,by omega,order,all⟩

def sameRows : List (Wire P) → List EntryResult → Prop
  | [],[] => True
  | v::vs,r::rs => aligned h v r ∧ sameRows vs rs
  | _,_ => False

theorem replay (vs : List (Wire P)) (cur : Cursor (series h)) (a : State (series h))
    (xs : List EntryResult)
    (ok : replayRows h.src h.seen h.book.prior.title h.choice (series h) vs cur = .ok (a,xs)) :
    sameRows h (vs.filter (marked h.src h.seen)) xs := by
  induction vs generalizing cur xs with
  | nil =>
    rw [replayRows] at ok
    split at ok <;> try contradiction
    cases ok
    trivial
  | cons v vs ih =>
    rw [replayRows] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i z opt step
    split at ok <;> try contradiction
    rename_i last tail rest
    cases ok
    have later := ih _ _ rest
    cases opt with
    | none =>
      have empty := (normal _ _ _ _ _ _ _ _ step).1
      simpa [List.filter,marked,empty,List.isEmpty,prepend] using later
    | some row =>
      have ne := (posted _ _ _ _ _ _ _ _ _ step).1
      have yes : marked h.src h.seen v = true := by
        unfold marked
        cases e : entries h.src h.seen v with
        | nil => exact False.elim (ne e)
        | cons => rfl
      simp only [List.filter,yes,prepend,sameRows]
      exact ⟨align _ _ _ _ _ step,later⟩

theorem allRows (ok : accepted h) : sameRows h (rows h) h.book.disputed := by
  obtain ⟨_,_,_,_,_,_,_,_,a,s,_⟩ := (TransferShares.exact ..).mp ok
  change settle h.src h.seen h.book.prior.title h.choice (series h) h.stop = .ok _ at s
  unfold settle at s
  split at s <;> try contradiction
  split at s <;> try contradiction
  rename_i vs got
  rw [rows,got]
  exact replay _ _ _ _ _ s

end Obligations.Audit.TransferSharesJoint
