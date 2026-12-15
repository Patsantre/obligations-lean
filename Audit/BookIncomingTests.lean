import Audit.BookIncomingTwin
namespace Obligations.Audit.BookIncoming
open DebtAssumption
open Surety (Moment)

def pair (msg delay cut : Nat) :=
  let a := deal ⟨false,false,false⟩ (some ⟨delay,0⟩)
  let t := Moment.mk cut 0
  let m := some (Moment.mk msg 0)
  (a.decide (direct a ⟨2,0⟩ t m) t t,
   a.decide (advance a ⟨2,0⟩ t ⟨1,0⟩ m) t t)

def business (c : Clause) :=
  let a := {deal ⟨true,true,true⟩ none with signers := .creditorAndIncoming,clause := c}
  (a.decide (direct a ⟨2,0⟩ ⟨9,0⟩ none) ⟨9,0⟩ ⟨9,0⟩).map fun d => (d.finding,d.mode)

theorem modes :
    business .ordinary = .ok (.transferred,.solidary) ∧
    business .release = .ok (.transferred,.replacement) ∧
    business .subsidiary = .ok (.transferred,.subsidiary) := by
  repeat' first | rfl | apply And.intro

theorem pending :
    ((pair 4 6 3).1.map Decision.finding) = .ok .noConsent ∧
    ((pair 4 6 3).2.map Decision.finding) = .ok .awaitingNotice ∧
    ((pair 4 6 4).2.map Decision.finding) = .ok .notYetEffective ∧
    ((pair 4 6 6).2.map Decision.mode) = .ok .replacement := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookIncoming
