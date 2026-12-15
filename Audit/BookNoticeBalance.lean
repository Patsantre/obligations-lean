import Audit.BookNoticeSpans
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def noticeData (d : Distribution) (n : Nat) :=
  ∃ pos, afterNotice d = .ok (some pos) ∧
    pos.right = continued.id ∧ pos.debtor = continued.debtor ∧ pos.holder = some continued.holder ∧
    pos.assigned = n ∧ pos.assigned + pos.discharged = (assignedValue d provedIV).holderLeft

theorem readNoticePosition (d : Distribution) (h : testNotice d.remaining.surety = true)
    (pos : 0 < d.remaining.surety) : noticeData d (amountOf d.remaining.surety) := by
  have same : afterNotice (sample d.remaining.surety) = afterNotice d := rfl
  unfold testNotice at h
  rw [same] at h
  cases he : afterNotice d with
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

variable (e : Edit) (cash : Nat)
local notation "D" => allocation e cash

theorem noticeBalance (live : junior e cash < 1000) :
    noticeData D (successor e cash) := by
  have h := (amounts e cash).2.1
  apply readNoticePosition
  · exact allNotice _ (Nat.zero_le _) (by omega)
  omega

def noticeRoute (d : Distribution) :=
  (afterNotice d).toOption.join.bind fun pos => routeOf pos.assigned

theorem routeStable : noticeRoute D = rebuild D := by
  by_cases h : junior e cash < 1000
  · obtain ⟨p,hp,_,_,_,a,_⟩ := noticeBalance e cash h
    rw [recomputed (hasAmount e cash h)]
    unfold noticeRoute
    rw [hp]
    change routeOf p.assigned = _
    rw [a]
  have z : junior e cash = 1000 := by have := (amounts e cash).1; omega
  obtain ⟨zero,_,none⟩ := noResale e cash z
  have same : noticeRoute D = noticeRoute (sample (D).remaining.surety) := rfl
  rw [same,zero,none]
  rfl

theorem sameBalances (live : junior e cash < 1000) :
    ∃ u v, reviewed limited D provedIV 5 endDate enteredIV examined = .ok (some u) ∧
      afterNotice D = .ok (some v) ∧ u.right = v.right ∧ u.debtor = v.debtor ∧
      u.holder = v.holder ∧ u.assigned = v.assigned ∧ u.discharged = v.discharged := by
  obtain ⟨u,hu,r,d,w,a,b⟩ := hasAmount e cash live
  obtain ⟨v,hv,s,f,y,c,g⟩ := noticeBalance e cash live
  exact ⟨u,v,hu,hv,r.trans s.symm,d.trans f.symm,w.trans y.symm,a.trans c.symm,by omega⟩

end Obligations.Audit.BookEarlySale
