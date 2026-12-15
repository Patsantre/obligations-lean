import Audit.BookTraceLoanDueBuild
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

namespace Due
variable (f : Desk.Form Party Bank) (c : Contract)

def ready := c.validParts && match Desk.readForm f with
  | none => false
  | some docs =>
    match decode docs with
    | none => false
    | some p =>
      match processing p with
      | none => false
      | some v => (loadLoan (receive v.out p.onDay v.split) c).toOption.isSome

theorem ready_exact : ready f c = true ↔ accepted f c := by
  unfold ready accepted extract
  cases Desk.readForm f with
  | none => simp [bind,Option.bind]
  | some docs =>
    cases e : decode docs with
    | none => simp [e,bind,Option.bind]
    | some p =>
      cases a : processing p with
      | none => simp [e,a,bind,Option.bind]
      | some v =>
        simp only [e,a,bind,Option.bind,Bool.and_eq_true]
        have valid := (compute_exact ..).mp a
        have active := valid.2.2.2.2.2.2.2.2.1.ended
        constructor
        · rintro ⟨parts,loaded⟩
          cases g : loadLoan (receive v.out p.onDay v.split) c with
          | error err => simp [g,Except.toOption] at loaded
          | ok l => exact can_report l p.day p.cut p.p.demand _ c active g parts
        rintro ⟨o,ok⟩
        obtain ⟨parts,l,_,g,_⟩ := (report_exact ..).mp ok
        exact ⟨parts,by simp [g,Except.toOption]⟩

theorem replace_actions (h : ready f c = true) (xs : List Entry)
    (parts : ({c with actions := xs} : Contract).validParts = true) :
    ready f {c with actions := xs} = true := by
  rw [ready,Bool.and_eq_true] at h ⊢
  exact ⟨parts,h.2⟩

theorem both (h : ready f c = true) (r : Timing.Reading) :
    ready f (Timing.project r c) = true :=
  replace_actions f c h _ (Timing.valid _ _ (by rw [ready,Bool.and_eq_true] at h; exact h.1))

theorem check_exact : Net.checkRow (observe f c) = ready f c :=
  Bool.eq_iff_iff.mpr ((observe_exact f c).trans (ready_exact f c).symm)
end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
