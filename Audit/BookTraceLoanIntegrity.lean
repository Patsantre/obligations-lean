import Audit.BookTraceLoanConflict
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (mode : Mode) (v : View)

theorem initial {f : Desk.Form Party Bank} {profile : Profile} (t : File f profile) :
    t.generated t.start := by
  obtain ⟨p,h,read,d⟩ := t
  subst profile
  exact ⟨Events.decideAmount p.q p.wish,(Events.selection p.q d.input.2.1 p.wish).1,rfl⟩

theorem linked_report {f : Desk.Form Party Bank} (t : File f sarbash)
    (c : Contract) (r : Report Party) :
    extract f c = .ok r ↔
      ∀ (s : Origin.Source Party sarbash), t.generated s →
        obtained s.book.out c s.book.cut s.book.day s.book.p.demand r := by
  constructor
  · intro h s gen
    obtain ⟨y,ok,rfl⟩ := gen
    exact (extract_exact t (t.updated y ok).1 c r).mp h
  intro all
  apply (extract_exact t (unchanged_frame t.start) c r).mpr
  exact all _ (initial t)

theorem distinct_evidence (test : (I → Cash → Nat) → Prop)
    (ok : joined fs held atFile cs mode v test)
    (rs : J → Report Party)
    (run : ∀ i, extract (fs (atFile i)) (cs i) = .ok (rs i))
    (i j : J)
    (same : requestList fs atFile (fun k => suits v (rs k)) i =
      requestList fs atFile (fun k => suits v (rs k)) j)
    (separate : (rs j).result.confirmed + (rs j).result.undecided < (rs i).result.confirmed) :
    key mode (cs i) (rs i) ≠ key mode (cs j) (rs j) := by
  obtain ⟨_,_,other,read,fit⟩ := (joined_exact ..).mp ok
  have e : other = rs := funext fun k => Except.ok.inj ((read k).symm.trans (run k))
  subst other
  intro eq
  have bad := fit i j eq same
  have le := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans bad (Nat.min_le_right _ _))
  exact Nat.not_le_of_lt separate le

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
