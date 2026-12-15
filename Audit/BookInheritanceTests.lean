import Audit.BookInheritanceTimeline
namespace Obligations.Audit.BookInheritance
open StatutoryDebt

def high : List Row → Nat
  | [] => 0
  | r::xs => max (r.usedMax+r.award) (high xs)

theorem reduce (who : P) (xs : List Row) (cap used bound : Nat) (h : History who cap used xs)
    (l : high xs ≤ bound) (u : bound ≤ cap) : History who bound used xs := by
  induction h with
  | nil => exact .nil _
  | @cons r rs prev n a b c p tail ih =>
    rw [high] at l
    rw [amount] at p
    exact .cons a b c ((amount ..).mpr (by omega)) (ih (by omega))

def search (xs : List Row) := (BookBridge.through (high xs)).any fun n => test n 0 xs

theorem search_iff (who : P) (xs : List Row) :
    search xs = true ↔ ∃ n, History who n 0 xs := by
  simp only [search,List.any_eq_true,BookBridge.mem,timeline who]
  constructor
  · exact fun ⟨n,_,h⟩ => ⟨n,h⟩
  rintro ⟨n,h⟩
  by_cases u : n ≤ high xs
  · exact ⟨n,u,h⟩
  exact ⟨high xs,Nat.le_refl _,reduce who xs n 0 _ h (Nat.le_refl _) (by omega)⟩

def rows := [Row.mk 100 0 90 40,Row.mk 100 0 90 60]

theorem apart (who : P) : common who rows 100 ∧ ¬ ∃ n, History who n 0 rows := by
  constructor
  · simp [common,rows,exact,fits]
  rw [← search_iff]
  decide

theorem reverse : test 100 0 rows.reverse = true := by decide

end Obligations.Audit.BookInheritance
