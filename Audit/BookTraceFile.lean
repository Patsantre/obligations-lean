import Audit.BookTraceBuild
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

variable {r : Profile} (f : Desk.Form Party Bank)

structure File (r : Profile) where
  packet : Packet Party Bank
  original : Desk.describes f (strip packet)
  reading : packet.q.reading = r
  data : Data packet

theorem unique_file (a b : File f r) : a = b := by
  have eq := Option.some.inj (((Desk.read_exact _ _).mpr a.original).symm.trans
    ((Desk.read_exact _ _).mpr b.original))
  have p := decode_unique _ _ eq rfl
  cases a
  cases b
  simp only at p
  cases p
  congr 1
  apply deterministic

theorem file_of_match (p : Packet Party Bank) (original : Desk.describes f (strip p))
    (v : Result String Party) (s : Origin.Source Party r) (m : Matches p v s) :
    Nonempty (File f r) := by
  have read : p.q.reading = r := by rw [← m.court]; exact s.reading
  have localOK : LocalChecks p := ⟨original.2.2⟩
  have pass := (admission p localOK read).mpr ⟨v,s,m⟩
  obtain ⟨d⟩ := (data_exact p).mpr ⟨localOK,pass⟩
  exact ⟨p,original,read,d⟩

def recast {a b : Profile} (eq : a = b) (s : Origin.Source Party a) : Origin.Source Party b :=
  eq ▸ s

namespace File
variable {f} (t : File f r)
def selected := Events.decideAmount t.packet.q t.packet.wish

theorem permitted : BookSanctions.allowed t.packet.q t.selected :=
  (Events.selection t.packet.q t.data.input.2.1 t.packet.wish).1

noncomputable def atChoice (y : Option Nat) (ok : BookSanctions.allowed t.packet.q y) :=
  recast t.reading (buildAt t.packet t.data y ok).source

noncomputable def start := t.atChoice t.selected t.permitted

end File
end OriginTrace
end Obligations.Audit.BookFill.Intake
