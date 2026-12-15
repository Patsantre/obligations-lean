import Audit.BookRanksPact
import Audit.BookCoercionTogether
namespace Obligations.Audit.BookRanks
open Consistency Composition

open Intercreditor IntercreditorConsistency
variable (a : Assessment IntercreditorConsistency.History Unit) (p : Position)

/-- Начальное требование старшего банка уменьшается на фактически
переданную сумму. Сама договорная доля до передачи остаётся резервом. -/
def recorded (r : Row) :=
  r.opening = a.history.opening.junior ∧ r.paid = a.history.receipt.paid ∧
  r.promised = a.history.share ∧ r.sent + p.stillToForward = r.promised

theorem lift_record (w : Witness allocation a p) :
    ∃ r, recorded a p r ∧ matchesRows a.history.opening.senior [r] p := by
  obtain ⟨eq,s,j⟩ := w.1
  have cap := a.history.receipt.withinClaim
  let r : Row := ⟨a.history.opening.junior,a.history.receipt.paid,a.history.share,
    a.history.share - p.stillToForward,cap,a.history.fromPayment,Nat.sub_le ..⟩
  refine ⟨r,⟨rfl,rfl,rfl,?_⟩,?_⟩
  · change a.history.share - p.stillToForward + p.stillToForward = a.history.share
    omega
  change p.claims.senior + p.claims.junior + a.history.receipt.paid =
    a.history.opening.senior + a.history.opening.junior at eq
  simp only [matchesRows,total,List.foldr,r,due,pending]
  omega

theorem extra_bank (w : Witness allocation a p) (xs : List Row) :
    (∃ r q, recorded a p r ∧ matchesRows a.history.opening.senior (r::xs) q) ↔
      total Row.promised xs + p.stillToForward ≤ p.claims.senior := by
  obtain ⟨r,h,m⟩ := lift_record a p w
  rw [← extension _ _ xs p m]
  constructor
  · rintro ⟨t,q,g,k⟩
    have le := (possible_exact ..).mp ⟨q,k⟩
    apply (possible_exact ..).mpr
    change r.promised + total Row.promised xs ≤ _
    change t.promised + total Row.promised xs ≤ _ at le
    rw [h.2.2.1,← g.2.2.1]
    exact le
  rintro ⟨q,k⟩
  exact ⟨r,q,h,k⟩

theorem chronology (w : Witness allocation a p) :
    p.claims.senior - p.stillToForward = a.history.opening.senior - a.history.share := by
  obtain ⟨_,s,j⟩ := w.1
  omega

end Obligations.Audit.BookRanks
