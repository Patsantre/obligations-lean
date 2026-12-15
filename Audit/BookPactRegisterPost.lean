import Audit.BookPactRegisterRun
namespace Obligations.Audit.BookPactRegister
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Case) (xs : List Case) (detail : Bool)

open Intercreditor BookRanks
variable (payments : Stream)

def issued (v : Version) :=
  ∃ q, BookRanks.valid (pact v) q ∧
    run q (limits v) payments ∧ ∃ h : volume payments ≤ q.stillToForward,
      (q.forward (volume payments) h).claims.total + total Row.paid (book v) =
        8 + total Row.opening (book v)

theorem issuedExact (v : Version) (ok : feasible v = true) :
    issued payments v ↔ allowed v payments = true := by
  constructor
  · rintro ⟨q,validQ,h,_⟩
    exact (posting _ _ validQ payments).mp h
  intro yes
  obtain ⟨q,h⟩ := (feasibility ..).mp ok
  have can := (posting _ _ h payments).mpr yes
  refine ⟨q,h,can,((runExact ..).mp can).1,?_⟩
  rw [forwardingPreservesTotal]
  exact once _ _ q h.2

def continued :=
  shared part objected intact yes seq delta f g a m mail gs x xs detail ∧
    ∀ w ∈ x :: xs, issued payments w.2

def post := check delta f g a m mail gs x xs detail &&
    (x :: xs).all fun w => allowed w.2 payments

theorem post105 :
    post delta f g a m mail gs x xs detail payments = true ↔
    continued part objected intact yes seq delta f g a m mail gs x xs detail payments := by
  rw [post,continued,Bool.and_eq_true,decision105 part objected intact yes seq,List.all_eq_true]
  apply and_congr_right
  intro h
  have law := ((together105 ..).mp h).2
  exact ⟨fun yes w u => (issuedExact payments w.2 (law w u).1).mpr (yes w u),
    fun yes w u => (issuedExact payments w.2 (law w u).1).mp (yes w u)⟩

theorem complete105 :
    continued part objected intact yes seq delta f g a m mail gs x xs true payments ↔
    shared part objected intact yes seq delta f g a m mail gs x xs true ∧ issued payments x.2 := by
  constructor
  · exact fun h => ⟨h.1,h.2 x (by simp)⟩
  rintro ⟨h,first⟩
  refine ⟨h,?_⟩
  have law := ((together105 ..).mp h).2
  have each := (named105 ..).mp h |>.2
  have pass := (issuedExact payments x.2 (law x (by simp)).1).mp first
  intro w u
  rw [issuedExact _ _ (law w u).1,allowedExact]
  intro who
  unfold limits
  rw [← each w u who]
  exact (allowedExact ..).mp pass who

theorem reorder105 (other : Stream) (eq : ∀ w, paid w payments = paid w other) :
    continued part objected intact yes seq delta f g a m mail gs x xs detail payments ↔
    continued part objected intact yes seq delta f g a m mail gs x xs detail other := by
  simp only [← post105,post,Bool.and_eq_true,List.all_eq_true,allowedExact,eq]

end Obligations.Audit.BookPactRegister
