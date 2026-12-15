import Audit.BookIntakeBankFile
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Origin Versions
abbrev Documents (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] :=
  PacketData Party Bank (BankFile Party) (Till Party Bank)

variable {Bank : Type} [DecidableEq Bank] (z : Documents Party Bank) (p : Packet Party Bank)

def strip := p.replaceBank (unpack p.bank)

def decode := z.bank.read.map (fun b => z.replaceBank b)

theorem decode_strip : decode (strip p) = some p := by
  change (unpack p.bank).read.map _ = _
  rw [BankFile.read_unpack]
  rfl

theorem decode_exact : decode z = some p ↔ strip p = z := by
  constructor
  · unfold decode
    cases h : z.bank.read with
    | none => simp
    | some b =>
      intro e
      have hb := (z.bank.read_exact b).mp h
      change some (z.replaceBank b) = some p at e
      cases e
      change z.replaceBank (unpack b) = z
      rw [hb]
      rfl
  rintro rfl
  exact decode_strip p

theorem decode_unique {q : Packet Party Bank} (a : strip p = z) (b : strip q = z) : p = q :=
  Option.some.inj (((decode_exact z p).mpr a).symm.trans ((decode_exact z q).mpr b))

end Obligations.Audit.BookFill.Intake
