import Audit.BookIntakeBuild
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
variable {r : Profile}

theorem source_bounds (s : Source Party r) : bankOK (bankData s.bank) s.difference = true := by
  obtain ⟨x,h⟩ := Universal.viable s
  obtain ⟨⟨l,u⟩,_,eq⟩ := (amount_exact _ _).mp h
  cases e : s.difference with
  | none => exact Eq.refl true
  | some d =>
    change BookBankGap.passes (Origin.docs s).bank d = true
    rw [BookBankGap.passes,Bool.or_eq_true]
    left
    rw [BookBankGap.within,fixed_fee]
    have v := eq d e
    simp only [decide_eq_true_iff]
    omega

theorem admission (localOK : LocalChecks z) (read : z.q.reading = r) :
    passes z = true ↔ ∃ v, ∃ s : Source Party r, Matches z v s := by
  rw [passes_exact]
  constructor
  · rintro ⟨v,input,bound⟩
    subst r
    exact ⟨v,construct z localOK v input bound⟩
  rintro ⟨v,s,h⟩
  have b := source_bounds s
  rw [h.bank,h.observed] at b
  exact ⟨v,h.input,b⟩

def row (held : Bool) : Catalog.Row :=
  ⟨Catalog.stampOf (BookSanctions.hearing z.q).assessment,
    if held || z.q.terms.record.isSome then some (Events.decideAmount z.q z.wish) else none,
    Catalog.stampOf (BookBankGap.losses (bankData z.bank)),
    z.difference.map (fun d => d + (z.bank.award.grossLiability : Int))⟩

theorem row_exact {v} {s : Source Party r} (h : Matches z v s) (held : Bool) :
    row z held = Catalog.row s held := by
  simp only [row,Catalog.row,fee,h.court,h.choice,h.bank,h.observed]

end Obligations.Audit.BookFill.Intake
