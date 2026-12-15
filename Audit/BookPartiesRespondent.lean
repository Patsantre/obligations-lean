import Audit.BookFillPluralLaw
namespace Obligations.Audit.BookParties

open BookFill BookReadings SeveralDebtors PersonalDefenceConsistency
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}
  (w : GroupFile price) (t : Terms) (r : Profile) (y : (groupBlock w).values)

def member (p : P) := ∃ i, w.group.parties.member i = p

theorem outside_fails (p : P) (outside : ¬ member w p) :
    ¬ (record (memberFacts w) (w.group.parties.member w.affected) w.event p).PassesTwoChecks := by
  rw [otherDebtorUnchanged _ _ _ (fun e => outside ⟨_,e.symm⟩)]
  exact fun h => outside h.1.1

theorem personal_exact (sol : Block.solved t r (groupBlock w) (groupSource w) y)
    (q : Claim P Nat) : y .personal q ↔
      ∃ i, q = memberClaim w i ∧ (w.group.facts i).PassesTwoChecks := by
  have check := (sol .personal).1 q
  refine check.trans ?_
  change (q.claimant = price.seller ∧ q.respondent = q.respondent ∧
    q.requested = Content.perform (BookCoDebtors.remaining w.group)) ∧
    (record (memberFacts w) (w.group.parties.member w.affected) w.event q.respondent).PassesTwoChecks ↔ _
  constructor
  · rintro ⟨⟨hc,_,ha⟩,ok⟩
    have mem : member w q.respondent := Classical.byContradiction fun no => outside_fails w _ no ok
    obtain ⟨i,hi⟩ := mem
    rw [← hi,member_record] at ok
    refine ⟨i,?_,ok⟩
    cases q
    simp_all [memberClaim]
  rintro ⟨i,rfl,ok⟩
  exact ⟨⟨rfl,rfl,rfl⟩,by simpa only [memberClaim,member_record]⟩

theorem no_outsider (sol : Block.solved t r (groupBlock w) (groupSource w) y)
    (q : Claim P Nat) (outside : ¬ member w q.respondent) : ¬ y .personal q := by
  intro h
  obtain ⟨i,rfl,_⟩ := (personal_exact w t r y sol q).mp h
  exact outside ⟨i,rfl⟩

theorem seller_not_debtor : ¬ member w price.seller := by
  rintro ⟨i,h⟩
  exact w.group.parties.outside i (h.trans w.group.seller.symm)

theorem closed_group_exists :
    ∃ z : (groupBlock w).values, Block.solved t r (groupBlock w) (groupSource w) z ∧
      sharedBalance w z ∧ ∀ q, z .personal q →
        member w q.respondent ∧ q.respondent ≠ price.seller := by
  obtain ⟨z,sol⟩ := Block.exists_solution _ _ _ _ (group_valid w t r)
  refine ⟨z,sol,shared_balance w t r z sol,?_⟩
  intro q h
  obtain ⟨i,rfl,_⟩ := (personal_exact w t r z sol q).mp h
  exact ⟨⟨i,rfl⟩,fun e => seller_not_debtor w ⟨i,e⟩⟩

end Obligations.Audit.BookParties
