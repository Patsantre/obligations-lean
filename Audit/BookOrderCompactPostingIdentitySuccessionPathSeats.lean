import Audit.BookOrderCompactPostingIdentitySuccessionPathDistinct
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path

def holder (seat : Seat) : Debtors P → Option P
  | .sole _ => none
  | .solidary x y | .subsidiary x y => some (if seat = .first then x else y)

def liability : Debtors P → Option Liability
  | .sole _ => none
  | .solidary .. => some .solidary
  | .subsidiary .. => some .subsidiary

def changes (seat : Seat) : Deed P → Prop
  | .substitute j .. => j.seat = seat
  | _ => False

variable (seen : Moment) (ch : ClaimTransfer.Character)
theorem pairStep (d : Deed P) (s : Step P) (p : proven seen ch d s)
    (mode : Liability) (h : liability s.prior.debtors = some mode) (seat : Seat) :
    liability s.next.debtors = some mode ∧
    (holder seat s.next.debtors ≠ holder seat s.prior.debtors ↔ changes seat d) := by
  cases d with
  | assign => obtain ⟨_,_,_,_,_,rfl⟩ := p; cases h
  | assume => obtain ⟨_,_,_,_,_,_,rfl⟩ := p; cases h
  | jointSale =>
    obtain ⟨_,_,_,rfl⟩ := p
    exact ⟨h,by simp [JointSale.step,changes]⟩
  | substitute j a facts t x =>
    obtain ⟨_,dec,k,_,_,_,_,_,rfl⟩ := p
    have ne := Ne.symm (differentSigners seen a facts t dec k).2.1
    cases m : j.mode <;> cases u : j.seat <;> cases seat <;>
      simp [Change.step,Change.pair,m,u,liability,holder,changes,ne] at h ⊢ <;> exact h

theorem seats (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (v : Valid c seen ch a ds b) (i : Nat) (mode : Liability)
    (h : liability (a i).current.debtors = some mode) (seat : Seat) :
    liability (b i).current.debtors = some mode ∧
    (holder seat (b i).current.debtors ≠ holder seat (a i).current.debtors →
      ∃ d ∈ ds, inside (scope d) i ∧ changes seat d) := by
  induction v with
  | done => exact ⟨h,fun n => False.elim (n rfl)⟩
  | @step a b d ds s p k _ ih =>
    have step : liability (write s a i).current.debtors = some mode ∧
        (holder seat (write s a i).current.debtors ≠ holder seat (a i).current.debtors →
          inside (scope d) i ∧ changes seat d) := by
      rw [write]
      split
      · next u =>
        have e := (k.2.2.2.2 i u).1
        rw [e] at h ⊢
        have r := pairStep _ _ _ _ p mode h seat
        rw [← (recorded _ _ _ _ p).2]
        exact ⟨r.1,fun n => ⟨u,r.2.mp n⟩⟩
      exact ⟨h,fun n => False.elim (n rfl)⟩
    obtain ⟨m,tail⟩ := ih step.1
    refine ⟨m,?_⟩
    intro n
    by_cases e : holder seat (write s a i).current.debtors = holder seat (a i).current.debtors
    · obtain ⟨x,u,y⟩ := tail (fun w => n (w.trans e))
      exact ⟨x,.tail _ u,y⟩
    exact ⟨d,.head _,step.2 e⟩

theorem supportedStep (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (v : Valid c seen ch a ds b) (d : Deed P) (m : d ∈ ds) : ∃ s, proven seen ch d s := by
  induction v with
  | done => cases m
  | step p _ _ ih =>
    rcases List.mem_cons.mp m with rfl|u
    · exact ⟨_,p⟩
    exact ih u

theorem seatDemands (f : File P) (reg : Register P) (z w : Snapshot P) (r t : Setoff.Result P)
    (q p : Demand P) (file : reg (address q) = some (.sequence f))
    (key : address p = address q) (e : w.input.seen = z.input.seen)
    (le : p.span.cut.before q.span.cut = false)
    (first : supports (normalize reg) z r q) (last : supports (normalize reg) w t p)
    (i : Nat) (u : within q i) (v : within p i)
    (mode : Liability) (h : liability q.roles.debtors = some mode) (seat : Seat) :
    liability p.roles.debtors = some mode ∧
    (holder seat p.roles.debtors ≠ holder seat q.roles.debtors →
      ∃ (j : Change P), ∃ ag facts stamp part s,
        Deed.substitute j ag facts stamp part ∈ f.deeds ∧
        j.seat = seat ∧ q.span.cut.before stamp = true ∧ p.span.cut.before stamp = false ∧
        inside part i ∧ j.justified ag facts stamp z.input.seen part s) := by
  obtain ⟨_,_,_,_,_,_,⟨a,ha,ka⟩,_⟩ := (normalized_exact _ _ _ _ _ file).mp first
  obtain ⟨_,_,_,_,_,_,⟨b,hb,kb⟩,_⟩ := (normalized_exact reg w t p f (key.symm ▸ file)).mp last
  rw [e] at hb
  have hist := ((extendHistory _ _ _ _ le a b ha).mp hb).2
  have x : (a i).current = q.roles := Option.some.inj (ka i u)
  have y : (b i).current = p.roles := Option.some.inj (kb i v)
  have res := seats _ _ _ _ _ _ hist i mode (by rw [x]; exact h) seat
  rw [x,y] at res
  refine ⟨res.1,?_⟩
  intro n
  obtain ⟨d,m,inPart,c⟩ := res.2 n
  obtain ⟨s,proof⟩ := supportedStep _ _ _ _ _ _ hist d m
  simp [interval,List.mem_filter,during,active,mem_sort] at m
  cases d with
  | substitute j ag facts stamp part =>
    exact ⟨j,ag,facts,stamp,part,s,m.1,c,m.2.1,m.2.2,inPart,proof⟩
  | _ => cases c

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
