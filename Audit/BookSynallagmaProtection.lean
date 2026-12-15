import Audit.BookSynallagmaBalance
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

def late (i : Side) := ∃ w, (t.deadline i).period s j i t.calendar day =
  .ok (.determined w) ∧ w.last < day

def uncovered := remaining s j .provider day * s.unitPrice

theorem shield (m : Measure) (ex : t.relation = .exchange)
    (delay : late s t j day .provider) (pro : t.scope .customer m = .proportional) :
    protection s t j .customer m none day =
      .ok ⟨min (remaining s j .customer day) (uncovered s j day),.unnecessary⟩ := by
  obtain ⟨w,e,u⟩ := delay
  simp [protection,ex,Side.other,pro,e,u,bind,Except.bind,pure,Except.pure,Except.mapError,
    uncovered,Exchange.value]
  split
  · rename_i h
    rcases h with h|h <;> simp [h]
  rename_i h
  cases b : w.last.decLt day <;> simp_all
  let x := remaining s j .customer day
  let y := uncovered s j day
  split
  · rename_i err z
    change (if x ≤ y then Except.ok x else Except.ok y : Except Issue Nat) = .error err at z
    split at z <;> contradiction
  rename_i v z
  change (if x ≤ y then Except.ok x else Except.ok y : Except Issue Nat) = .ok v at z
  change Except.ok (Protection.mk v .unnecessary) = (Except.ok (Protection.mk (min x y) .unnecessary) : Except Issue Protection)
  split at z <;> cases z <;> simp_all [Nat.min_eq_left,Nat.min_eq_right,Nat.le_of_not_ge]

theorem partition :
    remaining s j .customer day =
      min (remaining s j .customer day) (uncovered s j day) +
      (delivered s j day - paid s j day) := by
  have ⟨a,b⟩ := bounded s j day
  unfold delivered at a
  unfold paid at b
  simp only [remaining,uncovered,Exchange.total,delivered,paid,Nat.mul_sub_right_distrib]
  omega

end Obligations.Audit.BookSynallagma
