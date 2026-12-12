import Audit.SetoffPostingConsistency

namespace Obligations.Audit.SetoffTargetBalance
open Setoff Discharge SetoffPostingConsistency

/-- Объём проводок данного заявления по обязанности с указанным договором,
предметом, должником и кредитором. -/
def postedTo [DecidableEq P] (r : Result P) (id : String) (key : Target String P) :=
  volume id (r.book.records.filter (fun row => row.target == key))

def elsewhere [DecidableEq P] (r : Result P) (id : String) (active passive : Target String P) :=
  volume id (r.book.records.filter (fun row => row.target != active && row.target != passive))

private theorem partition [DecidableEq P] (rows : List (Record String P)) (id : String)
    (a p : Target String P) (distinct : a ≠ p) :
    volume id (rows.filter (fun row => row.target == a)) +
    volume id (rows.filter (fun row => row.target == p)) +
    volume id (rows.filter (fun row => row.target != a && row.target != p)) = volume id rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [bne] at ih
    cases ha : row.target == a <;> cases hp : row.target == p
    case true.true => exact False.elim (distinct ((of_decide_eq_true ha).symm.trans (of_decide_eq_true hp)))
    all_goals simp only [List.filter,ha,hp,bne, Bool.not_true,Bool.not_false,Bool.and_self,
      Bool.false_and,Bool.and_false,volume] <;> omega

/-- После успешного проведения по двум разным обязанностям совпадение обеих
сумм с размером зачёта исключает положительные записи по третьей обязанности. -/
theorem accounts_exact [DecidableEq P] (b : Book String P) (ns : List (Notice P))
    (seen : Surety.Moment) (r : Result P) (run : evaluate b ns seen = .ok r)
    (id : String) (listed : id ∈ ns.eraseDups.map (·.id))
    (a p : Target String P) (distinct : a ≠ p) (expected : Nat) :
    (r.applied id = expected ∧ postedTo r id a = expected ∧ postedTo r id p = expected) ↔
      (postedTo r id a = expected ∧ postedTo r id p = expected ∧ elsewhere r id a p = 0) := by
  have split := partition r.book.records id a p distinct
  rw [public_volume b ns r (evaluate_paired _ _ _ _ run) id listed] at split
  change postedTo r id a + postedTo r id p + elsewhere r id a p = 2 * r.applied id at split
  omega

end Obligations.Audit.SetoffTargetBalance
