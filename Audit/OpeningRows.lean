import Audit.OpeningTrace

namespace Obligations.Audit.OpeningRows
open ClaimTransfer LedgerGrid SeriesOpening OpeningTrace GrantBound
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

theorem filtered {K E : Type} (rs : List (Entry K E)) (p : Entry K E → Bool)
    (ok : PaymentPrefix.sorted rs) : PaymentPrefix.sorted (rs.filter p) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    rw [PaymentPrefix.sorted] at ok
    cases h : p r <;> simp only [List.filter,h,if_true,Bool.false_eq_true,if_false]
    · exact ih ok.2
    exact ⟨fun y m => ok.1 _ (List.mem_filter.mp m).1,ih ok.2⟩

theorem unique {K E : Type} (xs ys : List (Entry K E)) (sx : PaymentPrefix.sorted xs)
    (sy : PaymentPrefix.sorted ys) (eq : ∀ r, r ∈ xs ↔ r ∈ ys) : xs = ys := by
  obtain ⟨a,h⟩ := PaymentPrefix.initial xs ys sx sy (fun r => (eq r).mp)
    (fun _ _ y m _ => (eq y).mpr m)
  obtain ⟨b,e⟩ := PaymentPrefix.initial ys xs sy sx (fun r => (eq r).mpr)
    (fun _ _ y m _ => (eq y).mp m)
  have x := congrArg List.length h
  have y := congrArg List.length e
  simp only [List.length_append] at x y
  have zero : a.length = 0 := by omega
  have empty : a = [] := by cases a <;> simp at zero ⊢
  simpa [empty] using h.symm

variable (price : Denominated P I)
def stamp := price.chain.base.proposal.move.effective

theorem same (t : Moment) (xs ys : List (Row String P I))
    (late : t.before (stamp price) = false)
    (short : (before price (stamp price)).base.paymentRows (stamp price) = .ok xs)
    (long : (before price t).base.paymentRows t = .ok ys) :
    ys.filter (early price.chain) = xs := by
  refine unique _ _ (filtered _ _ (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial
    PaymentPrefix.insert _ _ long)) (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial
    PaymentPrefix.insert _ _ short) ?_
  intro r
  rw [List.mem_filter,VisiblePayments.exact _ _ _ _ _ _ long,VisiblePayments.exact _ _ _ _ _ _ short]
  simp only [before,VisiblePayments.visible,List.mem_filter,early,stamp] at *
  constructor
  · rintro ⟨⟨⟨m,_⟩,eq,_,after⟩,lt⟩
    exact ⟨⟨m,lt⟩,eq,by simp [Moment.before] at lt ⊢; omega,after⟩
  rintro ⟨⟨m,lt⟩,eq,_,after⟩
  have le : t.before r.time = false := by simp [Moment.before] at late lt ⊢; omega
  have earlier : r.time.before t = true := by simp [Moment.before] at late lt ⊢; omega
  exact ⟨⟨⟨m,earlier⟩,eq,le,after⟩,lt⟩

theorem pre (s : State price.chain)
    (ok : (before price (stamp price)).atTime (stamp price) = .ok s) :
    ∃ xs a, (before price (stamp price)).base.paymentRows (stamp price) = .ok xs ∧
      PaidBefore.replay price.chain xs (start price.chain) = .ok a ∧
      s.account.byPerformance = a.account.byPerformance := by
  let c := before price (stamp price)
  have ir : (stamp price).before c.base.proposal.move.effective = false := by
    simp [stamp,c,before,Moment.before]
  obtain ⟨xs,a,_,rows,read,_,_,_,last⟩ := report c _ s ir ok
  have all (r) (m : r ∈ xs) : early c r = true :=
    (List.mem_filter.mp ((VisiblePayments.exact _ _ _ _ _ _ rows r).mp m).1).2
  have eq : xs.filter (early c) = xs := by
    clear rows read last
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.filter,all r (.head _),if_true]
      congr 1
      exact ih (fun y m => all y (.tail _ m))
  rw [eq] at read
  dsimp only [c] at read
  rw [PaidBefore.replaySame] at read
  exact ⟨xs,a,rows,read,last all⟩

end Obligations.Audit.OpeningRows
