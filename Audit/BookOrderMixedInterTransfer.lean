import Audit.BookOrderMixedInterEvents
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
variable (ns : Notices P) (seen : Moment) (b : Ledger P) (tickets : Queue P)

variable {r u : Relation}
local notation "D" => points ns seen b tickets
local notation "C" => cuts seen tickets
local notation "A" => admitted ns seen b tickets



theorem moveAccount (hu : chronological u) (ok : A u) (eq : preserves D r u)
    {t : Moment} (m : t ∈ C) {ps : Lines P} (paid : ∀ z ∈ ps, z.1 ∈ tickets)
    {stop : Option (Ticket P)} (here : ∀ p, stop = some p → p ∈ tickets)
    {out : Setoff.Result P} (h : account b ns t ps stop r out) :
    account b ns t ps stop u out := by
  obtain ⟨ys,tr,run⟩ := h
  have inside := stageIn ns seen b tickets m tr
  have same : takeAt r stop ys = takeAt u stop ys := by
    cases stop with
    | none => rfl
    | some p =>
      exact filterAgree ys _ _ (fun x k =>
        eq _ (inside _ k) _ (pointIn ns seen b tickets (here p rfl)))
  refine ⟨ys,moveTrace ns seen b tickets hu ok eq m tr,?_⟩
  have covered : ∀ s ∈ takeAt u stop ys, event s ∈ D := by
    intro s mem
    apply inside
    cases stop with
    | none => exact mem
    | some => exact (List.mem_filter.mp mem).1
  unfold compute at run ⊢
  rw [same,chain_same ns seen b tickets eq paid _ covered] at run
  exact run

theorem transfer (hu : chronological u) (ok : A u) (eq : preserves D r u)
    {ps lines : Lines P} {xs : Queue P} {out : Setoff.Result P}
    (m : Route ns seen b r ps xs lines out) (paid : ∀ z ∈ ps, z.1 ∈ tickets)
    (pending : ∀ p ∈ xs, p ∈ tickets) : Route ns seen b u ps xs lines out := by
  induction m with
  | finish h => exact .finish (moveAccount ns seen b tickets hu ok eq (.head _) paid
      (by intros; contradiction) h)
  | @post ps xs p ys x rows out pick first step _ ih =>
    have active := pending p ((removed pick p).mpr (.inl rfl))
    have rem := fun y k => pending y ((removed pick y).mpr (.inr k))
    have here : ∀ q, some p = some q → q ∈ tickets := by
      intro q h; cases h; exact active
    have more : ∀ z ∈ ps ++ [(p,x)], z.1 ∈ tickets := by
      intro z k
      rcases (memberJoin ..).mp k with old|last
      · exact paid z old
      simp at last
      subst z; exact active
    refine .post pick ⟨first.1,?_⟩ ?_ (ih more rem)
    · intro y k
      rw [← eq _ (pointIn ns seen b tickets active) _ (pointIn ns seen b tickets (rem y k))]
      exact first.2 _ k
    obtain ⟨l,a,s,z,c,h⟩ := step
    have time := cutIn seen tickets active
    exact ⟨l,moveAccount ns seen b tickets hu ok eq time paid here a,s,z,
      moveAccount ns seen b tickets hu ok eq time more here c,h⟩

theorem transportAll (hu : chronological u) (ok : A u) (eq : preserves D r u)
    {lines : Lines P} {out : Setoff.Result P} (m : Route ns seen b r [] tickets lines out) :
    Route ns seen b u [] tickets lines out :=
  transfer ns seen b tickets hu ok eq m (by simp) (fun _ k => k)

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
