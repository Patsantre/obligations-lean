import Audit.BookPartiesMutual
namespace Obligations.Audit.BookParties

open BookFill BookReadings PersonalDefenceConsistency
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}
  (w : GroupFile price) (t : Terms) (r : Profile) (y : (groupBlock w).values)

def groupRelation : Relation P Nat (Fin w.n) where
  first := w.group.buyer
  duty i := ⟨w.group.parties.member i,price.seller,.perform (BookCoDebtors.remaining w.group)⟩
  distinct i := fun e => w.group.parties.outside i (e.trans w.group.seller.symm)
  mentioned _ := False
  grant _ _ _ := False

def query (q : Claim P Nat) : Query P Nat := ⟨q.claimant,q.respondent,q.requested⟩

theorem group_right (q : Claim P Nat) :
    right (groupRelation w) (query q) ↔ ∃ i, q = memberClaim w i := by
  constructor
  · rintro ⟨i,(hc|⟨_,_,bad⟩),hd,hx⟩
    · refine ⟨i,?_⟩
      cases q
      simp only [query,groupRelation] at hc hd hx
      simp [memberClaim,hc,hd,hx]
    cases bad
  rintro ⟨i,rfl⟩
  exact ⟨i,.inl rfl,rfl,rfl⟩

theorem matches_after_checks (sol : Block.solved t r (groupBlock w) (groupSource w) y)
    (q : Claim P Nat) :
    y .personal q ↔ right (groupRelation w) (query q) ∧
      (SeveralDebtors.record w.facts (w.group.parties.member w.affected)
         w.event q.respondent).PassesTwoChecks := by
  rw [personal_exact w t r y sol,group_right]
  constructor
  · rintro ⟨i,rfl,yes⟩
    rw [w.factsAgree i] at yes
    exact ⟨⟨i,rfl⟩,yes⟩
  rintro ⟨⟨i,rfl⟩,yes⟩
  exact ⟨i,rfl,by rw [w.factsAgree i]; exact yes⟩

theorem untouched (sol : Block.solved t r (groupBlock w) (groupSource w) y)
    (q : Claim P Nat) (ne : q.respondent ≠ w.group.parties.member w.affected) :
    y .personal q ↔ right (groupRelation w) (query q) ∧ (w.facts q.respondent).PassesTwoChecks := by
  rw [matches_after_checks w t r y sol,SeveralDebtors.otherDebtorUnchanged _ _ _ ne]

theorem unique_index (q : Claim P Nat) (i j : Fin w.n)
    (e : q = memberClaim w i) (f : q = memberClaim w j) : i = j :=
  w.group.parties.distinct i j (congrArg Claim.respondent (e.symm.trans f))

end Obligations.Audit.BookParties
