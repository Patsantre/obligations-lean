import Audit.BookImputeRank
import Audit.BookImputeTie
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

def basePair (a b : Key) := binary a.date b.date a.secured b.secured

def rule (a b : Key) :=
  if precedes a b then Order.firstThen .first
  else if a = b then .proportional else .firstThen .second

theorem ranked_pair (a b : Key) : choose (basePair a b) = .ok (rule a b) := by
  obtain ⟨_|_,i⟩ := a <;> obtain ⟨_|_,j⟩ := b <;>
    simp [basePair,rule,precedes,binary,choose,intent,ordinary,chronological,dates,
      pure,Except.pure,bind,Except.bind]
  all_goals repeat' split
  all_goals first | rfl | omega

def format (a b : Key) (r : Amounts) :=
  if precedes a b then [[r.first],[r.second]]
  else if a = b then [[r.first,r.second]] else [[r.second],[r.first]]

def rows (a b : Key) (v : Amounts) : Input :=
  [(a,⟨1,v.first⟩),(b,⟨2,v.second⟩)]

theorem pair_sort (a b : Key) (v : Amounts) : amounts (rows a b v) = format a b v := by
  simp only [amounts,rows,sort,insert,format]
  split <;> first | rfl | split <;> rfl

theorem single (x y paid : Nat) :
    scaled (total [x]) (min paid (total [x])) [x] [y] ↔ y = min paid x := by
  constructor
  · intro h
    simpa [total] using conservation _ _ paid h
  rintro rfl
  simp [scaled,total,Nat.min_le_right]

theorem pair_iff (a b : Key) (v r : Amounts) (paid : Nat) :
    execute (amounts (rows a b v)) paid = some (format a b r) ↔
      (rule a b).Allows v (min paid v.total) r := by
  rw [pair_sort]
  unfold format rule
  split
  · rw [run,funded,single,funded,single]
    simp only [total,Nat.add_zero,Order.Allows,Amounts.total]
    simp only [funded,and_true]
    omega
  split
  · exact tied ..
  rw [run,funded,single,funded,single]
  simp only [total,Nat.add_zero,Order.Allows,Amounts.total]
  simp only [funded,and_true]
  omega

end Obligations.Audit.BookImpute
