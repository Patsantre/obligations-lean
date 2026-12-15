import Audit.BookIntakeFinal
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Desk
open PaymentAllocation BookRevaluation
variable {Bank : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

structure Ticket (Party Bank : Type) where
  goods : Type
  office : Type
  standard : Type
  source : Type
  sales : Sales String Party goods
  file : Dossier sales Bank office
  cash : BookCash.Cash sales standard source
  refusal : BookCash.Refusal
  index : Nat

def ticketOf (d : Till Party Bank) (i : Nat) : Ticket Party Bank :=
  ⟨d.goods,d.office,d.standard,d.source,d.sales,d.file,d.cash,d.refusal,i⟩

@[noinline, nospecialize] def calculation {K P I B L U V : Type} {s : Sales K P I}
    [DecidableEq K] [DecidableEq B] [DecidableEq P]
    (g : Dossier s B L) (c : BookCash.Cash s U V) := do
  let a ← (BookCash.before g c).toOption
  let z ← (BookCash.insert g c a).toOption
  let days ← (BookCash.journal g c z).toOption
  return (a,z,days)

def assemble (t : Ticket Party Bank) : Option (Till Party Bank) :=
  match t.file.wires.rows.get? t.index, calculation t.file t.cash with
  | some entryValue,some (a,z,days) =>
    some ⟨t.goods,t.office,t.standard,t.source,t.sales,t.file,t.cash,a,z,days,t.refusal,entryValue⟩
  | _,_ => none

theorem member {Y : Type} {x : Y} {xs : List Y} : x ∈ xs ↔ ∃ i, xs.get? i = some x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,h⟩)
      · exact ⟨0,rfl⟩
      exact ⟨i+1,h⟩
    rintro ⟨_|i,h⟩
    · exact .inl (Option.some.inj h).symm
    exact .inr ⟨i,h⟩

end Desk
end Obligations.Audit.BookFill.Intake
