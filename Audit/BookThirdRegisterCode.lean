import Audit.BookThirdRegisterRow
namespace Obligations.Audit.BookThirdRegister
open ThirdPartyPayment BookPayer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open RecipientPayment SubstitutePerformance

abbrev Code := Grounds × Parties × Events
def code (v : Version) (day : Nat) : Code := (grounds v.proposal,parties v,events v day)
def assessed (v : Version) (day : Nat) (r : Code) :=
  legal v.proposal r.1 ∧ responsible v r.2.1 ∧ methods v day r.1 r.2.2

theorem assessedExact (v : Version) (day : Nat) (r : Code) :
    assessed v day r ↔ r = code v day := by
  rcases r with ⟨g,p,e⟩
  simp only [assessed,legalExact,responsibleExact,code,Prod.mk.injEq]
  apply and_congr_right
  rintro rfl
  rw [methodsExact]

def differs (v : Version) (d : Nat) :=
  (events v d).2.1 ≠ (events v d).1 ∨ (events v d).2.2.2 ≠ (events v d).2.2.1

theorem differsExact (v : Version) (d : Nat) :
    differs v d ↔ extra v.proposal = true ∧
      (ready v.setoff d ∨ (v.deposit.ground ≠ .none ∧
      (bill v.proposal v.basis).payableFrom ≤ v.deposit.lodged.day ∧
      v.deposit.outcome.creditVisible d = true)) := by
  have k := (correct v.proposal).2.1
  have j := (correct v.proposal).1
  change (grounds v.proposal).listed = (bill v.proposal v.basis).offer.mustAccept at k
  change (grounds v.proposal).required =
    author (bill v.proposal v.basis).offer v.proposal.neighbour at j
  simp only [differs,events,k,j,offset_exact,deposit_exact]
  rw [offset_difference,deposit_difference,extraExact]
  constructor
  · rintro (⟨k,u⟩|⟨k,u⟩)
    · exact ⟨k,.inl u⟩
    exact ⟨k,.inr u⟩
  rintro ⟨k,u|u⟩
  · exact .inl ⟨k,u⟩
  exact .inr ⟨k,u⟩

def amount (e : Option AmountOnDay) := e.elim 0 AmountOnDay.amount
def hypothetical (v : Version) (e : Option AmountOnDay) := balance v.basis (amount e)

theorem methodMoney (v : Version) (d : Nat) (b : Bool) :
    let z := offset v.setoff d b
    let a := hypothetical v z
    (v.setoff.activeAmount - amount z) + a.used = v.setoff.activeAmount ∧
    a.seller + a.used = 3000 ∧ a.excess = 0 := by
  have le : amount (offset v.setoff d b) ≤ v.setoff.activeAmount ∧
      amount (offset v.setoff d b) ≤ 3000 := by
    unfold offset
    split
    · exact ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have n := numerical v.basis (amount (offset v.setoff d b))
  have k : (hypothetical v (offset v.setoff d b)).excess = 0 := Nat.sub_eq_zero_of_le le.2
  simp only [hypothetical,n.1,n.2.1,k]
  unfold hypothetical at k
  omega

end Obligations.Audit.BookThirdRegister
