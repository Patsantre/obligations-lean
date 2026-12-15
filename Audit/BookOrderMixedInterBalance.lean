import Audit.BookOrderMixedInterRoute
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
open BatchPayments (sum)
variable {ns : Notices P} {seen : Moment} {r : Relation}
variable {b : Ledger P} {ps : Lines P} {xs : Queue P} {rows : Lines P} {out : Setoff.Result P}

theorem uniqueRoute (hr : chronological r) (m : Route ns seen b r ps xs rows out)
    {rs : Lines P} {z : Setoff.Result P} (k : Route ns seen b r ps xs rs z) :
    rows = rs ∧ out = z := by
  induction m generalizing rs z with
  | finish a =>
    cases k with
    | finish c =>
      exact ⟨rfl,uniqueAccount hr a c⟩
    | post pick _ _ _ => cases pick
  | post pick first paid _ ih =>
    cases k with
    | finish => cases pick
    | post other head done rest =>
      obtain ⟨rfl,rfl⟩ := next_unique hr pick other first head
      cases debit_unique _ _ _ _ hr paid done
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem once (m : Route ns seen b r ps xs rows out) (f : Ticket P → Nat) :
    sum (fun z => f z.1) rows = sum f xs := by
  induction m with
  | finish => rfl
  | post pick _ _ _ ih => rw [sum,ih,remove_sum f pick]

theorem cash (m : Route ns seen b r ps xs rows out) :
    sum (fun z => z.2.1.total) rows + sum (fun z => z.2.2 .unapplied) rows =
      sum (fun p => p.payment.payment.cash) xs := by
  induction m with
  | finish => rfl
  | @post _ _ p _ x _ _ pick _ paid _ ih =>
    obtain ⟨_,_,⟨_,_,_,_,_,_,w⟩,_⟩ := paid
    have eq : x.2 .unapplied + x.1.total = p.payment.payment.cash := w.1.2.2.2
    rw [remove_sum _ pick,sum,sum]
    dsimp only
    omega

theorem finalAccount (m : Route ns seen b r ps xs rows out) :
    account b ns seen (ps ++ rows) none r out := by
  induction m with
  | finish a => simpa using a
  | post _ _ _ _ ih => simpa [List.append_assoc] using ih

theorem includes (m : Route ns seen b r ps xs rows out) (p : Ticket P) :
    p ∈ xs ↔ ∃ x, (p,x) ∈ rows := by
  induction m with
  | finish => simp
  | post pick _ _ _ ih =>
    rw [removed pick,ih]
    simp only [List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (eq|⟨x,h⟩)
      · exact ⟨_,.inl ⟨eq,rfl⟩⟩
      exact ⟨x,.inr h⟩
    rintro ⟨x,(h|h)⟩
    · exact .inl h.1
    exact .inr ⟨x,h⟩

theorem ordered (m : Route ns seen b r ps xs rows out) : orderedRows r rows := by
  induction m with
  | finish => trivial
  | post _ first _ rest ih =>
    refine ⟨?_,ih⟩
    rintro ⟨p,x⟩ h
    exact first.2 p ((includes rest p).mpr ⟨x,h⟩)

theorem noDuplicate (hr : chronological r) (m : Route ns seen b r ps xs rows out) (e : Event) :
    sum (fun p => if point p = e then 1 else 0) xs ≤ 1 := by
  induction m with
  | finish => simp [sum]
  | @post _ _ p ys _ _ _ pick first _ _ ih =>
    rw [remove_sum _ pick]
    split
    · rename_i eq
      subst e
      have none (zs : Queue P) (h : ∀ q ∈ zs, r (point p,point q) = true) :
          sum (fun q => if point q = point p then 1 else 0) zs = 0 := by
        induction zs with
        | nil => rfl
        | cons z zs sub =>
          have ne : point z ≠ point p := by
            intro same
            have bad := h z (.head _)
            rw [same,hr.1.irrefl] at bad
            contradiction
          rw [sum,if_neg ne,sub (fun _ k => h _ (.tail _ k))]
      simp [none ys first.2]
    simpa using ih


end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
