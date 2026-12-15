import Audit.BookOrderMixedInterShared
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Bridge
open BatchPayments (Debt)

variable {r : Relation} {ls : Lines P} {out : Setoff.Result P}
theorem uniqueLine (hr : chronological r) (ok : orderedRows r ls)
    {x y : Ticket P × Answer} (a : x ∈ ls) (b : y ∈ ls) (eq : point x.1 = point y.1) :
    x = y := by
  induction ls with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp a with rfl|m <;> rcases List.mem_cons.mp b with rfl|n
    · rfl
    · have h := ok.1 _ n
      rw [eq,hr.1.irrefl] at h
      contradiction
    · have h := ok.1 _ m
      rw [eq,hr.1.irrefl] at h
      contradiction
    exact ih ok.2 m n

theorem eachItem {s t : Chain.State} {es : List Chain.Entry} (h : Reconciled ls out s es t)
    {e : Chain.Entry} (m : e ∈ es) :
    ∃ a c, Chain.step a e = .ok c ∧ item ls out a c e = true := by
  induction h with
  | nil => contradiction
  | cons step checked _ ih =>
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨_,_,step,checked⟩
    exact ih k

variable {ks : Keys P} {ns : Notices P} {seen : Moment} {b : Ledger P} {xs : Queue P}
    {x : Extract P}

theorem receipt (hr : chronological r) (src : Source ks ns seen b xs x)
    (route : Route ns seen b r [] xs ls out) (same : agrees ks seen x ls out r)
    {p : Ticket P} {ans : Answer} (m : (p,ans) ∈ ls) :
    p.payment.payment.first = ks.primary ∧ p.payment.payment.second = ks.second ∧
    ∃ e ∈ Chain.sort r (entries x), money ks p = some e ∧ Chain.key e = point p ∧
      ∃ s t, Chain.step s e = .ok t ∧
        ans.1.first = s.debts.first - t.debts.first ∧
        ans.1.second = s.debts.second - t.debts.second ∧
        ans.2 .unapplied = t.unused - s.unused ∧
        ans.2 (.debt .first) = t.debts.first ∧ ans.2 (.debt .second) = t.debts.second := by
  have mem := (includes route p).mpr ⟨ans,m⟩
  obtain ⟨e,k,read⟩ := (encode_exact _ _ _ src.2.2.2.2.1).1 _ mem
  have found : e ∈ Chain.sort r (entries x) := (Chain.member_sort ..).mpr
    (List.mem_append_of_mem_left _ k)
  obtain ⟨_,_,checked,_⟩ := same.2
  obtain ⟨s,t,step,hit⟩ := eachItem checked found
  obtain ⟨first,second,_,_,eq⟩ := (money_exact ..).mp read
  refine ⟨first,second,e,found,read,(money_key ks read).1,s,t,step,?_⟩
  subst e
  simp only [item,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,and_assoc] at hit
  obtain ⟨z,k,link,_,rest⟩ := hit
  have identity := uniqueLine hr (ordered route) k m link
  subst z
  exact rest

theorem matchedOffset (src : Source ks ns seen b xs x) (same : agrees ks seen x ls out r)
    {s : Stage P} (m : s ∈ x.stages) :
    s.notice.delivered = some s.decision ∧ s.permitted = some true ∧
      ∃ e ∈ Chain.sort r (entries x), writeOff ks x.start.counter s = some e ∧
        Chain.key e = delivery s.notice.id s.decision ∧
        ∃ a c, Chain.step a e = .ok c ∧ out.applied s.notice.id = c.used - a.used := by
  obtain ⟨e,k,read⟩ := (encode_exact _ _ _ src.2.2.2.2.2).1 _ m
  have found : e ∈ Chain.sort r (entries x) := (Chain.member_sort ..).mpr
    (List.mem_append_of_mem_right _ k)
  obtain ⟨_,_,checked,_⟩ := same.2
  obtain ⟨a,c,step,hit⟩ := eachItem checked found
  obtain ⟨_,perm,del,eq⟩ := (writeOff_exact ..).mp read
  subst e
  exact ⟨del,perm,_,found,read,rfl,a,c,step,by simpa [item] using hit⟩

end Bridge
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
