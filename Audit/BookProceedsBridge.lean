import Audit.BookProceedsState
import Audit.BookProceedsTitle
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def linkData (d : Distribution) (n : Nat) :=
  ∃ pos, reviewed limited d provedIV 5 endDate enteredIV examined = .ok (some pos) ∧
    pos.right = continued.id ∧ pos.debtor = continued.debtor ∧ pos.holder = some continued.holder ∧
    pos.assigned = n ∧ pos.assigned + pos.discharged = (assignedValue d provedIV).holderLeft

theorem readPosition (d : Distribution) (h : testPosition d.remaining.surety = true)
    (pos : 0 < d.remaining.surety) : linkData d (amountOf d.remaining.surety) := by
  have same : positionOf (sample d.remaining.surety) = positionOf d := rfl
  unfold testPosition at h
  rw [same] at h
  unfold positionOf at h
  cases he : reviewed limited d provedIV 5 endDate enteredIV examined with
  | error e => rw [he] at h; exact False.elim (Nat.ne_of_gt pos (eq_of_beq h))
  | ok o =>
    cases o with
    | none => rw [he] at h; exact False.elim (Nat.ne_of_gt pos (eq_of_beq h))
    | some p =>
      rw [he] at h
      have v : 0 < d.remaining.surety ∧ p.right = continued.id ∧ p.debtor = continued.debtor ∧
          p.holder = some continued.holder ∧ p.assigned = amountOf d.remaining.surety ∧
          p.assigned + p.discharged = min 600 d.remaining.surety := of_decide_eq_true h
      exact ⟨p,he,v.2⟩

theorem linkedAmount {d : Distribution} {n : Nat} (route : DebtPath String)
    (h : linkData d n) (path : pathLink route limited d provedIV 5 endDate enteredIV examined) :
    route.amount = n := by
  obtain ⟨p,hp,_,_,_,a,_⟩ := h
  obtain ⟨_,_,_,_,_,_,q,hq,_,_,_,b,_⟩ := path
  rw [hp] at hq
  cases hq
  exact b.symm.trans a

theorem keepPath (d : Distribution) (h : linkData d 350) : follows d :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,h⟩

theorem connect {d : Distribution} {n : Nat} {r : DebtPath String}
    (h : linkData d n) (state : reconciled r n) :
    pathLink r limited d provedIV 5 endDate enteredIV examined := by
  obtain ⟨_,id,deb,who,cut,transfer,estate,eq,_⟩ := state
  obtain ⟨p,hp,i,b,c,a,total⟩ := h
  refine ⟨cut.symm,id,deb,who,?_,?_,p,hp,i.trans id.symm,b.trans deb.symm,?_,a.trans eq.symm,total⟩
  · rw [transfer]; rfl
  · rw [estate]; rfl
  rw [who]
  exact c

theorem recomputed {d : Distribution} {n : Nat} (h : linkData d n) :
    rebuild d = routeOf n := by
  obtain ⟨p,hp,_,_,_,a,_⟩ := h
  unfold rebuild
  rw [hp]
  subst n
  rfl

end Obligations.Audit.BookEarlySale
