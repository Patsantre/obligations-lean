import Audit.BookRelief
namespace Obligations.Audit.BookRelief
open BookElection ChoiceTiming Consistency Composition
variable {P : Type} (f : File P)

variable (j : Journal f) (c : Credit f) (h : Hearing f)
  (record : PerformanceInKind.CourtRecord (hearing f h))

def localResult (s : Branch) (day : Nat) (v : State) :=
  declaration f j s ∧ alternativeLaw f (subject f s) ∧
  match s with
  | .cash =>
    Money.remainingClaim (cashDuty f) Act.pay ⟨f.amount,c.offered⟩ rfl (payment f c day) =
      Money.paymentDuty f.buyer f.seller Act.pay v.money ∧ v.workOpen = false ∧ v.penalty = 0
  | .work =>
    v.money = 0 ∧ (v.workOpen = true ↔ (hearing f h).obligation.DueAndOutstanding day) ∧
      judgment f h record day v.penalty

private theorem injective (x y : Nat) :
    Money.paymentDuty f.buyer f.seller Act.pay x = Money.paymentDuty f.buyer f.seller Act.pay y ↔
      x = y := by
  cases x <;> cases y <;> simp [Money.paymentDuty]

theorem local_exact (s : Branch) (day : Nat) (after : h.day ≤ day) (v : State) :
    localResult f j c h record s day v ↔ candidate f j s ∧ v = state f c h record s day := by
  rw [candidate_exact]
  cases v with
  | mk m w p =>
    cases s
    · simp [localResult,cash_exact,injective,state,and_assoc,eq_comm]
    · simp only [localResult,← pending_exact f h day after,judgment_exact f h record day after,
        state,State.mk.injEq]
      cases w <;> cases pending f h day <;> simp [and_assoc]

structure Observation where
  day : Nat
  test : State → Prop

def fits (s : Branch) (o : Observation) :=
  h.day ≤ o.day ∧ ∃ v, localResult f j c h record s o.day v ∧ o.test v

theorem fits_exact (s : Branch) (o : Observation) :
    fits f j c h record s o ↔ h.day ≤ o.day ∧ candidate f j s ∧
      o.test (state f c h record s o.day) := by
  constructor
  · rintro ⟨after,v,w,test⟩
    obtain ⟨ok,rfl⟩ := (local_exact _ _ _ _ _ _ _ after _).mp w
    exact ⟨after,ok,test⟩
  · rintro ⟨after,ok,test⟩
    exact ⟨after,_,(local_exact _ _ _ _ _ _ _ after _).mpr ⟨ok,rfl⟩,test⟩

def shared (scope : Observation → Prop) :=
  ∃ s, candidate f j s ∧ ∀ o, scope o → fits f j c h record s o

theorem two_checks (scope : Observation → Prop) :
    shared f j c h record scope ↔ (∃ s, candidate f j s) ∧
      ∀ o u, scope o → scope u → ∃ s, fits f j c h record s o ∧ fits f j c h record s u := by
  constructor
  · rintro ⟨s,ok,all⟩
    exact ⟨⟨s,ok⟩,fun o u m n => ⟨s,all o m,all u n⟩⟩
  · rintro ⟨⟨s,ok⟩,pairs⟩
    by_cases cash : ∀ o, scope o → fits f j c h record .cash o
    · by_cases available : candidate f j .cash
      · exact ⟨.cash,available,cash⟩
      · refine ⟨s,ok,fun o m => ?_⟩
        exact False.elim (available ((fits_exact ..).mp (cash o m)).2.1)
    have bad : ∃ o, scope o ∧ ¬ fits f j c h record .cash o := by
      apply Classical.byContradiction
      intro none
      exact cash (fun o m => Classical.byContradiction (fun no => none ⟨o,m,no⟩))
    obtain ⟨o,m,no⟩ := bad
    have work (u) (n : scope u) : fits f j c h record .work u := by
      obtain ⟨chosen,a,b⟩ := pairs o u m n
      cases chosen
      · exact (no a).elim
      · exact b
    exact ⟨.work,((fits_exact ..).mp (work o m)).2.1,work⟩

end Obligations.Audit.BookRelief
