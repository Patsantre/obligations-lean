import Audit.BookPartiesUnknown
namespace Obligations.Audit.BookParties

open ReciprocalPerformance
variable {P A Item I : Type}

def reciprocalRoles (r : Relation P A I) (a b : P) :=
  ∃ i j, (r.duty i).debtor = a ∧ (r.duty i).creditor = b ∧
    (r.duty j).debtor = b ∧ (r.duty j).creditor = a ∧ (r.duty i).content ≠ (r.duty j).content

theorem single (r : Relation P A Unit) (a b : P) : ¬ reciprocalRoles r a b := by
  rintro ⟨⟨⟩,⟨⟩,_,_,_,_,h⟩
  exact h rfl

def bilateral (a b : P) (ne : a ≠ b) (x y : Content A) : Relation P A Side :=
  ⟨fun s => match s with
    | .provider => ⟨a,b,x⟩
    | .customer => ⟨b,a,y⟩,
    .provider,by intro i; cases i; exact ne; exact Ne.symm ne,
    fun _ => False,fun _ _ _ => False⟩

theorem two_way (a b : P) (ne : a ≠ b) (x y : Content A) (diff : x ≠ y) :
    reciprocalRoles (bilateral a b ne x y) a b ∧
    right (bilateral a b ne x y) ⟨b,a,x⟩ ∧ right (bilateral a b ne x y) ⟨a,b,y⟩ :=
  ⟨⟨.provider,.customer,rfl,rfl,rfl,rfl,diff⟩,
   ⟨.provider,.inl rfl,rfl,rfl⟩,⟨.customer,.inl rfl,rfl,rfl⟩⟩

def purchase (s : Sale P Item) (ne : s.seller ≠ s.buyer) :=
  bilateral s.seller s.buyer ne s.delivery.content s.payment.content

theorem purchase_exact (s : Sale P Item) (ne : s.seller ≠ s.buyer) (q : Query P (SaleAct Item)) :
    right (purchase s ne) q ↔ s.PrincipalClaim q.claimant q.respondent q.content := by
  constructor
  · rintro ⟨i,(e|⟨_,_,bad⟩),h⟩
    · cases i
      · exact .inl ⟨e,h⟩
      · exact .inr ⟨e,h⟩
    · cases bad
  rintro (⟨e,h⟩|⟨e,h⟩)
  · exact ⟨.provider,.inl e,h⟩
  · exact ⟨.customer,.inl e,h⟩

theorem sale_exchange (s : Sale P (Item × Nat)) (ne : s.seller ≠ s.buyer)
    (unitPrice : Nat) (units : 0 < s.item.2) (pos : 0 < unitPrice)
    (price : s.priceRubles = s.item.2 * unitPrice) :
    let x := Exchange.ofSale s unitPrice units pos price
    ∀ side, (purchase s ne).duty side = x.obligation side (x.total side) := by
  intro x side
  cases side
  · rfl
  change Obligation.mk _ _ (.perform (SaleAct.pay s.priceRubles)) =
    Obligation.mk s.buyer s.seller (.perform (SaleAct.pay (s.item.2 * unitPrice)))
  rw [price]

inductive UseAct (Item : Type) where
  | provide (thing : Item)
  | giveBack (thing : Item)

def freeUse (a b : P) (ne : a ≠ b) (item : Item) :=
  bilateral a b ne (.perform (UseAct.provide item)) (.perform (.giveBack item))

theorem return_same_thing (a b : P) (ne : a ≠ b) (item : Item) :
    reciprocalRoles (freeUse a b ne item) a b ∧
    right (freeUse a b ne item) ⟨b,a,.perform (.provide item)⟩ ∧
    right (freeUse a b ne item) ⟨a,b,.perform (.giveBack item)⟩ :=
  two_way _ _ _ _ _ (by intro h; cases h)

end Obligations.Audit.BookParties
