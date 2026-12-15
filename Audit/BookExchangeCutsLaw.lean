import Audit.BookExchangeCutsWindow
namespace Obligations.Audit.BookExchangeCuts
open ReciprocalPerformance BookSynallagma BookLodgeTrace BookLodging BookDepositCuts Deposit
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {P A : Type} (s : Exchange P A) (j : Journal) (f : File)

variable (t : Terms) (sent stop c : Nat)

theorem cap (ex : t.relation = .exchange) (delay : late s t j sent .provider)
    (pro : t.scope .customer .refuse = .proportional) :
    protection s t j .customer .refuse none sent (some c) =
      .ok ⟨min (min (remaining s j .customer sent) c) (uncovered s j sent),.unnecessary⟩ := by
  obtain ⟨w,e,u⟩ := delay
  simp [protection,ex,Side.other,pro,e,u,bind,Except.bind,pure,Except.pure,Except.mapError,
    uncovered,Exchange.value]
  split
  · rename_i h
    rcases h with h|h <;> simp [h]
  rename_i h
  cases b : w.last.decLt sent <;> simp_all
  let x := min (remaining s j .customer sent) c
  let y := uncovered s j sent
  split
  · rename_i err z
    change (if x ≤ y then Except.ok x else Except.ok y : Except ReciprocalPerformance.Issue Nat) = .error err at z
    split at z <;> contradiction
  rename_i v z
  change (if x ≤ y then Except.ok x else Except.ok y : Except ReciprocalPerformance.Issue Nat) = .ok v at z
  change Except.ok (Protection.mk v .unnecessary) = (Except.ok (Protection.mk (min x y) .unnecessary) : Except ReciprocalPerformance.Issue Protection)
  split at z <;> cases z <;> simp_all [Nat.min_eq_left,Nat.min_eq_right,Nat.le_of_not_ge]

def refused :=
  exercised s t (view j f sent) .customer .refuse none (.received sent) c stop = .ok c

theorem initial (ex : t.relation = .exchange)
    (delay : late s t (view j f sent) sent .provider)
    (pro : t.scope .customer .refuse = .proportional)
    (ord : sent ≤ stop) (pos : 0 < c) :
    refused s j f t sent stop c ↔ c ≤ limit s j f sent := by
  have law := cap s (view j f sent) t sent c ex delay pro
  simp [refused,exercised,UnilateralExercise.Delivery.day,Nat.not_lt_of_ge ord,Nat.ne_of_gt pos,
    law,bind,Except.bind,pure,Except.pure,limit]
  split <;> (try split) <;> simp_all <;> omega

def lawful :=
  0 < c ∧ refused s j f t sent stop c ∧ fits s j f sent stop c

theorem lawfulExact (q : Cash f.venue f.lodged) (ok : calculate f = some q)
    (ex : t.relation = .exchange) (delay : late s t (view j f sent) sent .provider)
    (pro : t.scope .customer .refuse = .proportional) (ord : sent ≤ stop) :
    lawful s j f t sent stop c ↔ 0 < c ∧ c ≤ ceiling s j f sent stop := by
  rw [lawful,exactBound _ _ _ _ _ q ok ord]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨p,k⟩ => ⟨p,?_,k⟩⟩
  exact (initial _ _ _ _ _ _ c ex delay pro ord p).mpr
    (Nat.le_trans k (dominates s j f sent stop q ok sent (Nat.le_refl _) ord))

end Obligations.Audit.BookExchangeCuts
