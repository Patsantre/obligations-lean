import Audit.BookClaimRationalTests
import Audit.BookClaimRationalNormalize
namespace Obligations.Audit.BookClaimRationalFraction
open BookClaimRational BookClaimRationalOrder BookClaimRationalDecision
open BookClaimRationalCheck BookClaimRationalNormalize
open BookClaimCessionTests (buyer msg)
open BookClaimDivision (Line Row)
open BookClaimSeriesTests (equal)
open BookPointLinks (sample)
open BookClaimScale (magnify)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def r : Row := ⟨sample 1 2 11 11,equal⟩
def u : Row := ⟨{sample 2 7 12 12 with recipient := buyer},equal⟩
theorem prior : BookClaimMixed.prior buyer msg [r] := by
  intro q h
  have := (List.mem_cons.mp h).resolve_right (by simp)
  subst q
  exact ⟨rfl,rfl⟩
theorem later : BookClaimChannelsAccount.informed buyer msg [u] := by
  intro q h
  have := (List.mem_cons.mp h).resolve_right (by simp)
  subst q
  exact ⟨rfl,.inr rfl⟩

def d : Data :=
  ⟨⟨24,12⟩,21,buyer,msg,[magnify 3 r],[magnify 3 u],[⟨⟨4,2⟩,0⟩],by decide,
    BookClaimMixedScale.priorAt 3 _ _ _ prior,BookClaimMixedScale.afterAt 3 _ _ _ later,
    (BookClaimJournal.run_iff ..).mp rfl,by
      intro q h
      have := (List.mem_cons.mp h).resolve_right (by simp)
      subst q
      exact ⟨.proportional,rfl⟩⟩

theorem only (t : Trial d) : t.closed ↔ t.z = t.k := by
  have q := ((d.run_iff ..).mp t.success).2
  have h := t.bounds.1
  change t.k*1 ≤ t.z at h
  have eq : t.last.held.first = t.z-t.k := by
    change BookClaimChannels.legal (d.start t.k t.z) [magnify t.k (magnify 3 u)] t.ys at q
    have g : ∀ ys, BookClaimChannels.legal (d.start t.k t.z) [magnify t.k (magnify 3 u)] ys →
        (d.outcome t.k t.z ys).held.first = t.z-t.k := by
      intro ys v
      match ys with
      | [] => contradiction
      | [_] =>
        change t.k*24-t.k*21+t.z-t.k*4 = t.z-t.k
        omega
      | _::_::_ => exact False.elim v.2
    exact g _ q
  have y := t.buyer
  change t.last.acquired = t.k*21-t.z-t.k*21 at y
  unfold Trial.closed
  omega

theorem witness105 :
    calculate ⟨8,4⟩ 7 [r] [u] = some (true,false) ∧
    (∀ t : Trial d, t.closed ↔ t.z = t.k) ∧
    (∀ t : Trial d, t.closed → ¬ ∃ z, t.z = t.k*(3*z)) ∧
    attainable buyer msg ⟨8,4⟩ 7 [r,u] true ∧ attainable buyer msg ⟨8,4⟩ 7 [r,u] false := by
  have i : BookClaimScale.known [r] := by
    intro q h
    have := (List.mem_cons.mp h).resolve_right (by simp)
    subst q
    exact ⟨.proportional,rfl⟩
  have j : BookClaimScale.known [u] := by
    intro q h
    have := (List.mem_cons.mp h).resolve_right (by simp)
    subst q
    exact ⟨.proportional,rfl⟩
  obtain ⟨x,y,e,p,q⟩ := BookClaimRationalNormalize.exact buyer msg ⟨8,4⟩ 7 [r] [u] (by decide)
    prior later i j
  have ok : calculate ⟨8,4⟩ 7 [r] [u] = some (true,false) := rfl
  rw [ok] at e
  cases Option.some.inj e
  refine ⟨ok,only,?_,p.mp rfl,q.mp rfl⟩
  rintro t h ⟨z,g⟩
  rw [(only t).mp h] at g
  have := Nat.eq_of_mul_eq_mul_left t.pos (show t.k*1 = t.k*(3*z) by simpa using g)
  omega

end Obligations.Audit.BookClaimRationalFraction
