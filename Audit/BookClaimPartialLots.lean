import Audit.BookClaimPartial
namespace Obligations.Audit.BookClaimPartialLots
open BookClaimPartial ClaimTransfer
open BookPointLinks (Receipt paid)
open BookClaimCession (original direct Letter)
set_option maxHeartbeats 3000000

variable {face : Nat} (buyer : String) (n : Letter)
def record (s : Ledger face) : List Receipt → List (Nat × AtOld) → Ledger face → Prop
  | [],[],t => t = s
  | r::rs,l::ls,t => supported buyer n r = true ∧
    ∃ x, l = (r.id,{credited := x}) ∧ x ≤ (if early buyer n r then r.amount else 0) ∧
      (post s r x).otherUnapplied = s.otherUnapplied ∧ record (post s r x) rs ls t
  | _,_,_ => False

def feasible (s : Ledger face) (rs : List Receipt) (z : Nat) (t : Ledger face) :=
  ∃ ls, record buyer n s rs ls t ∧ ls.map Prod.fst = rs.map Receipt.id ∧
    BookRemit.Feasible .all (ls.map Prod.snd) z

theorem head (id x : Nat) (ls : List (Nat × AtOld)) (z : Nat) :
    BookRemit.Feasible .all (((id,({credited := x} : AtOld))::ls).map Prod.snd) z ↔
    x ≤ z ∧ BookRemit.Feasible .all (ls.map Prod.snd) (z-x) := by
  rw [BookRemit.exact,BookRemit.exact]
  simp only [List.map,BookRemit.bound,AtOld.owed,AtOld.forwarded,CollectionRule.share,
    Nat.add_zero,Nat.sub_zero]
  omega

theorem iff_trace (s : Ledger face) (rs : List Receipt) (z : Nat) (t : Ledger face) :
    feasible buyer n s rs z t ↔ trace buyer n s rs z t := by
  induction rs generalizing s z with
  | nil =>
    constructor
    · rintro ⟨ls,h,_,v⟩
      cases ls with
      | nil =>
        have q := (BookRemit.exact ..).mp v
        simp [BookRemit.bound] at q
        exact ⟨q,h⟩
      | cons => contradiction
    rintro ⟨rfl,rfl⟩
    exact ⟨[],rfl,rfl,.empty⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨ls,h,ids,v⟩
      cases ls with
      | nil => contradiction
      | cons l ls =>
        obtain ⟨a,x,rfl,c,ok,next⟩ := h
        obtain ⟨b,w⟩ := (head ..).mp v
        exact ⟨a,x,c,b,ok,(ih ..).mp ⟨ls,next,(List.cons.inj ids).2,w⟩⟩
    rintro ⟨a,x,c,b,ok,next⟩
    obtain ⟨ls,q,ids,w⟩ := (ih ..).mpr next
    exact ⟨(r.id,{credited := x})::ls,⟨a,x,rfl,c,ok,q⟩,by simp [ids],(head ..).mpr ⟨b,w⟩⟩

variable (rs : List Receipt) (part z : Nat)
def lower (face : Nat) := paid original rs - (face-part)
def upper := min (paid (early buyer n) rs) (part-paid direct rs)
def interval (face : Nat) := (∀ r ∈ rs, supported buyer n r = true) ∧
    paid direct rs ≤ part ∧ lower rs part face ≤ z ∧ z ≤ upper buyer n rs part

theorem range (le : part ≤ face) :
    (∃ t, feasible buyer n (start buyer face part) rs z t) ↔ interval buyer n rs part z face := by
  simp only [iff_trace,BookClaimPartial.exact,bounds,interval,start,Account.holderBalance,lower,upper]
  rw [Nat.sub_sub_self le]
  apply and_congr_right
  intro _
  omega

end Obligations.Audit.BookClaimPartialLots
