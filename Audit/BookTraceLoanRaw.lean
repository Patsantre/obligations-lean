import Audit.BookTraceLoanReport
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

def extract (f : Desk.Form Party Bank) (c : Contract) : Except Error (Report Party) :=
  match Desk.readForm f with
  | none => .error .documents
  | some docs =>
    match decode docs with
    | none => .error .documents
    | some p =>
      match processing p with
      | none => .error .documents
      | some v => computeReport (receive v.out p.onDay v.split) c p.cut p.day p.p.demand

theorem extract_exact {f : Desk.Form Party Bank} (t : File f sarbash)
    {s : Origin.Source Party sarbash} (h : Preserved t.start s) (c : Contract) (r : Report Party) :
    extract f c = .ok r ↔ obtained s.book.out c s.book.cut s.book.day s.book.p.demand r := by
  have processed : processing t.packet = some t.data.result := (compute_exact ..).mpr t.data.input.1
  unfold extract
  rw [(Desk.read_exact _ _).mpr t.original]
  simp only [decode_strip,processed]
  rw [h.posted,h.date,h.day,h.payments,t.matched.posted,t.matched.cut,t.matched.day,t.matched.payments]
  exact report_exact ..

inductive Mode where
  | short | dated | full
  deriving DecidableEq

def key (mode : Mode) (c : Contract) (r : Report Party) : Option Facts × (Entry → Prop) :=
  match mode with
  | .short => (none,fun _ => False)
  | .dated => (none,fun x => x ∈ c.actions)
  | .full => (some r.evidence,fun x => x ∈ c.actions)

inductive View where
  | original | byTerm | byTermAndPayment
  deriving DecidableEq

def suits (v : View) (r : Report Party) :=
  match v with
  | .original => r.filings
  | .byTerm => r.inTime
  | .byTermAndPayment => r.net

variable {I : Type} {J : Type _} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (mode : Mode) (v : View) (C : (I → Cash → Nat) → Prop)

def joined :=
  ∃ rs : J → Report Party, (∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j)) ∧
    detailed fs held atFile (fun j => suits v (rs j)) (fun j => key mode (cs j) (rs j))
      (fun j => (rs j).result) C

theorem joined_exact :
    joined fs held atFile cs mode v C ↔
      reconstructed fs held sarbash ∧ C (totals fs) ∧
      ∃ rs : J → Report Party, (∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j)) ∧
        compatibleClaims (fun j => key mode (cs j) (rs j))
          (requestList fs atFile (fun j => suits v (rs j))) (fun j => (rs j).result) := by
  unfold joined
  simp only [detailed_exact]
  constructor
  · rintro ⟨rs,e,h,c,fit⟩
    exact ⟨h,c,rs,e,fit⟩
  rintro ⟨h,c,rs,e,fit⟩
  exact ⟨rs,e,h,c,fit⟩

theorem failed (j : J) (e : Error) (bad : extract (fs (atFile j)) (cs j) = .error e) :
    ¬joined fs held atFile cs mode v C := by
  rintro ⟨rs,h,_⟩
  have eq := (h j).symm.trans bad
  contradiction

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
