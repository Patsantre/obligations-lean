import Audit.BookImputeTie
import Audit.BookQueueTests
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

open PaymentConsistency BookFill BookFill.ChargeTests
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def imputationAt (o : Order) : Assessment History Unit :=
  ⟨⟨⟨2150,100⟩,150,o⟩,⟨1,0⟩,⟨1,0⟩,()⟩

def sameOrder (p : Pair) :=
  choose p = .ok (.only .first) ∨ choose p = .ok (.firstThen .first)

theorem first_iff (o : Order) :
    Witness distribution (imputationAt o) ⟨150,0⟩ ↔ o = .only .first ∨ o = .firstThen .first := by
  constructor
  · intro h
    have e : o.Allows ⟨2150,100⟩ 150 ⟨150,0⟩ := h.1
    rcases o with (_|_)|(_|_)|_ <;> simp_all [Order.Allows,Nat.min_def]
  intro g
  have v : distribution.admissible (imputationAt o) := by
    rcases g with rfl|rfl
    · exact ⟨rfl,by decide,by change 150 ≤ 2150; decide⟩
    exact ⟨rfl,by decide,trivial⟩
  obtain ⟨u,w⟩ := distribution_realizable _ v
  have a : o.Allows ⟨2150,100⟩ 150 ⟨150,0⟩ := by
    rcases g with rfl|rfl <;> simp [Order.Allows,Amounts.total,Nat.min_def]
  have e := o.shares_unique _ _ _ _ a w.1
  rw [e]
  exact w

variable (y : Block.values (tillBlock counter))

def shared (p : Pair) :=
  ∃ (o : Order) (s : Amounts), choose p = .ok o ∧ Witness distribution (imputationAt o) s ∧
    (y .wire).debts = some (((PaymentComponents.Debt.mk 30 20 2100 0).settle s.first).remaining,
      ((PaymentComponents.Debt.mk 0 0 100 0).settle s.second).remaining) ∧
    (y .fee).result = (PaymentComponents.Debt.mk 30 20 2100 0).settle s.first

theorem shared_iff
    (h : Block.solved ⟨none,.prohibited⟩ BookReadings.sarbash (tillBlock counter) (tillSource counter) y)
    (p : Pair) : shared y p ↔ sameOrder p := by
  have w := (BookSite.counter_facts y h).2.2
  obtain ⟨f,u⟩ := BookQueue.fee y h
  constructor
  · rintro ⟨o,s,k,v,bank,_⟩
    have e := congrArg (fun z => z.2.principal) (Option.some.inj (bank.symm.trans w))
    change 100 - s.second = 100 at e
    have sum : s.first + s.second = 150 := v.1.2.2.1
    have z : s = ⟨150,0⟩ := by cases s; simp_all only [Amounts.mk.injEq]; omega
    subst s
    unfold sameOrder
    rw [k]
    exact ((first_iff o).mp v).imp (congrArg Except.ok) (congrArg Except.ok)
  intro g
  have ex : ∃ o, choose p = .ok o ∧ (o = .only .first ∨ o = .firstThen .first) := by
    rcases g with g|g
    · exact ⟨_,g,.inl rfl⟩
    exact ⟨_,g,.inr rfl⟩
  obtain ⟨o,k,m⟩ := ex
  exact ⟨o,_,k,(first_iff o).mpr m,w,(PaymentComponents.Settlement.mk.injEq ..).mpr ⟨f,u⟩⟩

end Obligations.Audit.BookImpute
