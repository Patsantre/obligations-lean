import Audit.BookStartCourse
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency

variable {P A : Type} [DecidableEq A] (debtor creditor : P)
  (f : Facultative (Content A)) (c : Course) (r : Policy) (t : SubstituteTender (Content A))

structure Delivery : Prop where
  correct : t.offered = f.substitute
  startedBy : ∃ b, c.start = some b ∧ b ≤ t.offeredOn
  same : t.creditedOn = c.credit

def permits := begun c r t.offeredOn

theorem tender_iff (h : Delivery f c t) :
    mayTender f c.formed c.due (permits c r t) .pending t = true ↔
      begun c r t.offeredOn = true := by
  obtain ⟨b,e,u⟩ := h.startedBy
  have v := Nat.le_trans (c.validStart b e) u
  by_cases time : t.offeredOn ≤ c.due
  · have g := (started c r t.offeredOn).mpr ⟨b,e,u,.inl (Nat.le_trans u time)⟩
    simp [mayTender,h.correct,v,time,g]
    rfl
  simp [mayTender,h.correct,v,time,permits]
  intro; rfl

theorem credit_iff (h : Delivery f c t) (day : Nat) :
    (MustTakeAt f c.formed c.due (permits c r t) .pending t day ∧
      ∃ k, t.creditedOn = some k ∧ k ≤ day) ↔ finished c r day = true := by
  rw [mustTakeAt_iff,tender_iff _ _ _ _ h,started,closed]
  constructor
  · rintro ⟨⟨_,b,e,_,v⟩,k,p,u⟩
    exact ⟨b,k,e,h.same.symm.trans p,v,u⟩
  rintro ⟨b,k,e,p,v,u⟩
  obtain ⟨x,g,w⟩ := h.startedBy
  cases Option.some.inj (e.symm.trans g)
  have recd := h.same.trans p
  exact ⟨⟨Nat.le_trans (t.creditAfterOffer _ recd) u,b,e,w,v⟩,k,recd,u⟩

theorem unpaid (h : Delivery f c t) (day : Nat) :
    (datedMain debtor creditor f c.formed c.due (permits c r t) .pending t).DueAndOutstanding day ↔
      c.due ≤ day ∧ finished c r day = false := by
  rw [substitute_outstanding,credit_iff _ _ _ _ h]
  simp [DatedDuty.DueAndOutstanding]

theorem interval (h : Delivery f c t) (day : Nat) (late : c.due < day) :
    ((datedMain debtor creditor f c.formed c.due (permits c r t) .pending t).DueAndOutstanding day ∧
     state c r day ≠ .claimMain) ↔ state c r day = .replacing := by
  rw [unpaid _ _ _ _ _ _ h]
  cases a : begun c r day <;> cases b : finished c r day <;>
    simp [state,a,b,late,Nat.le_of_lt late]

theorem late_offer (h : Delivery f c t) :
    (permits c .byDeadline t = true ∧ mayTender f c.formed c.due false .pending t = false) ↔
      (∃ b, c.start = some b ∧ b ≤ c.due) ∧ c.due < t.offeredOn := by
  obtain ⟨b,e,u⟩ := h.startedBy
  have v := Nat.le_trans (c.validStart b e) u
  by_cases time : t.offeredOn ≤ c.due
  · have g : mayTender f c.formed c.due false .pending t = true := by
      simp [mayTender,h.correct,v,time]; rfl
    simp [g,Nat.not_lt_of_ge time]
  simp [permits,started,mayTender,h.correct,v,time,e,u,Nat.lt_of_not_le time]

end Obligations.Audit.BookStart
