import Audit.BookIntakeHear
import Audit.BookIntakeAssemble
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
variable {Bank I : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

abbrev Form (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] :=
  PacketData Party Bank (BankFile Party) (Ticket Party Bank)

def input (p : Documents Party Bank) (i : Nat) := p.replaceTill (ticketOf p.till i)

variable (z : Form Party Bank) (p : Documents Party Bank)

def describes :=
  input p z.till.index = z ∧ p.till.file.wires.rows.get? z.till.index = some p.till.transfer ∧
  TillLink p.till p.q

def readForm : Option (Documents Party Bank) :=
  match assemble z.till with
  | none => none
  | some till => if deskTest till z.q then some (z.replaceTill till) else none

theorem read_exact : readForm z = some p ↔ describes z p := by
  constructor
  · unfold readForm
    cases e : assemble z.till with
    | none => simp
    | some t =>
      simp only
      split
      · rename_i ok
        intro h
        cases h
        obtain ⟨eq,row,_,_,daily⟩ := (assemble_exact _ _).mp e
        have rebuilt : (z.replaceTill t).replaceTill (ticketOf t z.till.index) = z := by
          rw [eq]
          rfl
        exact ⟨rebuilt,row,(desk_exact _ _).mp ⟨ok,daily,member.mpr ⟨_,row⟩⟩⟩
      intro h
      contradiction
  rintro ⟨same,row,link⟩
  have eq : ticketOf p.till z.till.index = z.till := congrArg (fun x => x.till) same
  obtain ⟨a,b,c,_⟩ := link.checked.accepted
  have computation := (assemble_exact z.till p.till).mpr ⟨eq,row,a,b,c⟩
  have test := ((desk_exact _ _).mpr link).1
  have q : p.q = z.q := congrArg (fun x => x.q) same
  rw [q] at test
  simp only [readForm,computation,test,if_true,Option.some.injEq]
  exact (congrArg (fun x : Form Party Bank => x.replaceTill p.till) same).symm

end Desk
end Obligations.Audit.BookFill.Intake
