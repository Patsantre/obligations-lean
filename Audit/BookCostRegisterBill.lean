import Audit.BookCostRegisterCore
namespace Obligations.Audit.BookCostRegister
open PerformanceCosts BookTerms

inductive Item where
  | bank | delivery | materials
  deriving DecidableEq

abbrev Version := Evidence Item
abbrev Allocation := Item → Role
abbrev Prices := Nat × Nat
abbrev Report := (Nat × Nat) × Option (Role × Role × Role)

def items : List Item := [.bank,.delivery,.materials]
theorem covers (i : Item) : i ∈ items := by cases i <;> simp [items]

def share (o : Allocation) (i : Item) (n : Nat) (r : Role) :=
  if o i = r then n else 0

def total (p : Prices) (fee : Nat) (o : Allocation) (r : Role) :=
  share o .bank fee r + share o .delivery p.1 r + share o .materials p.2 r

def record (detail : Bool) (p : Prices) (fee : Nat) (o : Allocation) : Report :=
  ((total p fee o .debtor,total p fee o .creditor),
    if detail then some (o .bank,o .delivery,o .materials) else none)

theorem conserve (p : Prices) (fee : Nat) (o : Allocation) :
    total p fee o .debtor + total p fee o .creditor = fee + p.1 + p.2 := by
  have line (i : Item) (n : Nat) : share o i n .debtor + share o i n .creditor = n := by
    cases h : o i <;> simp [share,h]
  have a := line .bank fee
  have b := line .delivery p.1
  have c := line .materials p.2
  unfold total
  omega

theorem identify (a b : Allocation) :
    (∀ p, record false p 9 a = record false p 9 b) ↔ a = b := by
  refine ⟨fun h => ?_,by rintro rfl p; rfl⟩
  have d (p) := congrArg (fun r : Report => r.1.1) (h p)
  have u := d (0,0)
  have v := d (1,0)
  have w := d (0,1)
  simp [record,total,share] at u v w
  have bank : a .bank = b .bank := by
    cases e : a .bank <;> cases f : b .bank <;> simp_all
  rw [bank] at v w
  funext i
  cases i with
  | bank => exact bank
  | delivery => cases e : a .delivery <;> cases f : b .delivery <;> first | rfl | (simp [e,f] at v <;> omega)
  | materials => cases e : a .materials <;> cases f : b .materials <;> first | rfl | (simp [e,f] at w <;> omega)

theorem detailExact (p : Prices) (a b : Allocation) :
    record true p 9 a = record true p 9 b ↔ a = b := by
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have t := congrArg Prod.snd h
  simp [record] at t
  funext i
  cases i
  · exact t.1
  · exact t.2.1
  · exact t.2.2

end Obligations.Audit.BookCostRegister
