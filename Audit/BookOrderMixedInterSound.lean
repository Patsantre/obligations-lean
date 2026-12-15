import Audit.BookOrderMixedInterArchive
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

variable {root : Ledger P} {stamp : Moment}
variable {r : Relation} {ps : Lines P}
theorem sourceStage (ys : Stages P) (w u : Working root stamp)
    (ok : chain r ps ys w = .ok u) (m : Setoff.Match) (hit : m ∈ u.entries) :
    m ∈ w.entries ∨ ∃ s ∈ ys, reflects s m ∧ s.permitted ≠ none := by
  induction ys generalizing w with
  | nil =>
    cases Except.ok.inj ok
    exact .inl hit
  | cons s ss ih =>
    rw [chain] at ok
    cases e : applyStage s (visible r s ps) w with
    | error => simp [e,Except.bind] at ok
    | ok z =>
      simp only [e,Except.bind] at ok
      rcases ih z ok with prev|⟨a,k,h⟩
      · exact (oneStage _ _ _ _ e m prev).imp id (fun p => ⟨s,.head _,p⟩)
      exact .inr ⟨a,.tail _ k,h⟩

theorem revMem {A : Type} (x : A) (xs : List A) (h : x ∈ xs.reverse) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.reverse_cons,memberJoin] at h
    exact List.mem_cons.mpr (h.symm.imp (by simp) ih)

variable {b : Ledger P} {ns : Notices P} {t : Moment} {stop : Option (Ticket P)} {out : Setoff.Result P}
theorem frame (h : account b ns t ps stop r out) :
    out.asOf = t ∧ out.PairedToSource b ns ∧
    out.book = {ledger (base b ns t) ps with records := out.book.records} := by
  obtain ⟨ys,_,eq⟩ := h
  unfold compute at eq
  cases e : chain r ps (takeAt r stop ys) (init b ns t) with
  | error => simp [e,Except.map] at eq
  | ok w =>
    simp only [e,Except.map,Except.ok.injEq] at eq
    subst out
    refine ⟨rfl,?_,rfl⟩
    simp only [Result.PairedToSource,finish,rebase,List.reverse_reverse]
    exact w.paired

theorem volume (h : account b ns t ps stop r out) (doc : String) :
    SetoffPostingConsistency.volume doc out.book.records =
      SetoffPostingConsistency.volume doc (sourceBook b (ns.eraseDups.map (·.id))).records +
        2 * out.applied doc := by
  have v := SetoffPostingConsistency.paired_volume doc (frame h).2.1
  rw [List.reverse_reverse] at v
  exact v

theorem approved (h : account b ns t ps stop r out) (m : Setoff.Match) (hit : m ∈ out.entries) :
    (∀ p, stop = some p → r (decision m.declaration m.decision m.effective,point p) = true) ∧
    ∃ ys, trace b ns t r ys ∧ authorized t ns (takeAt r stop ys) m ∧
      ∃ d, r (delivery m.declaration d,decision m.declaration m.decision m.effective) = true ∧
        ∃ n ∈ ns, n.id = m.declaration ∧ n.delivered = some d ∧ n.permitted t = some true := by
  obtain ⟨ys,⟨xs,read,ord,g⟩,eq⟩ := h
  unfold compute at eq
  cases e : chain r ps (takeAt r stop ys) (init b ns t) with
  | error => simp [e,Except.map] at eq
  | ok w =>
    simp only [e,Except.map,Except.ok.injEq] at eq
    subst out
    have old := revMem m w.entries hit
    obtain ⟨s,a,tag,known⟩ := (sourceStage _ _ _ e m old).resolve_left (by simp [init])
    have mem : s ∈ ys := by
      cases stop with
      | none => exact a
      | some p => exact (List.mem_filter.mp a).1
    obtain ⟨src,time,bounds,d,del,eq⟩ := sourced b ns t read ord s mem
    obtain ⟨permit,notFalse,u,release,when⟩ := screenedAll t b ns xs read s
      (SetoffStages.source xs s ((order_mem ord s).mpr mem))
    have same := Option.some.inj (del.symm.trans release)
    subst u
    have yes : s.notice.permitted t = some true := by
      rw [← permit]
      cases q : s.permitted with
      | none => contradiction
      | some v => cases v <;> first | contradiction | rfl
    refine ⟨?_,ys,⟨xs,read,ord,g⟩,⟨s,a,tag,src,yes,?_,bounds,d,del,when,?_⟩,
      d,?_,s.notice,src,tag.1.symm,del,yes⟩
    · rintro p rfl
      rw [tag.1,tag.2.1,tag.2.2.1]
      exact (List.mem_filter.mp a).2
    · rw [tag.2.1]; exact time
    · rw [tag.2.1,tag.2.2.1,eq]
    have edge := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp g).2 s mem
    rw [tag.1,tag.2.1,tag.2.2.1]
    simpa [issued,event,del] using edge

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
