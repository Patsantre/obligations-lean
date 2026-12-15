import Audit.BookClaimRecipients
namespace Obligations.Audit.BookClaimTwoFunds
open BookClaimCession BookClaimJournal BookClaimDivision BookClaimRecipients
open BookPointLinks (Receipt paid)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 3000000

def others : List Row → List Line → List Receipt
  | r::rs,x::xs => {r.money with amount := x.share.second}::others rs xs
  | _,_ => []

variable (b : Amounts) (rs : List Row) (ls : List Line)
theorem counts (h : follows b rs ls) :
    paid (fun _ => true) (others rs ls) = (sums ls).share.second ∧
    (others rs ls).map Receipt.id = (portions rs ls).map Receipt.id := by
  induction rs generalizing b ls with
  | nil => cases ls <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨eq,ids⟩ := ih _ _ h.2
      simp only [others,paid,eq,sums,portions,List.map,ids]
      exact ⟨rfl,trivial⟩

def remits (x y : Nat) :=
  BookRemit.Feasible .all (lots (portions rs ls)) x ∧
  BookRemit.Feasible .all (lots (others rs ls)) y ∧
  (final b ls).first + x + paid direct (portions rs ls) = b.first ∧
  (final b ls).second + y + paid direct (others rs ls) = b.second ∧
  x+y+paid direct (portions rs ls)+paid direct (others rs ls)+(sums ls).spare = incoming rs

theorem exact (h : follows b rs ls) (x y : Nat) :
    remits b rs ls x y ↔ x = paid original (portions rs ls) ∧ y = paid original (others rs ls) := by
  rw [remits,due,due]
  constructor
  · exact fun a => ⟨a.1,a.2.1⟩
  rintro ⟨rfl,rfl⟩
  have a := splitPaid (portions rs ls)
  have c := splitPaid (others rs ls)
  rw [BookClaimPrecision.counted b rs ls h] at a
  rw [(counts b rs ls h).1] at c
  obtain ⟨p,q,r⟩ := conservation b rs ls h
  change (sums ls).share.first + (sums ls).share.second + _ = _ at r
  exact ⟨rfl,rfl,by omega,by omega,by omega⟩

end Obligations.Audit.BookClaimTwoFunds
