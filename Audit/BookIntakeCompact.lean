import Audit.BookIntakeCharacter
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
variable {Bank I : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

variable (zs : I → Form Party Bank) (held : I → Bool) (r : Profile)

open Versions
local notation "F" => fun i => summarize (zs i) (held i) r

def agrees : Option Catalog.Row → Option Catalog.Row → Bool
  | some a, some b => (Catalog.mismatch a b).isNone
  | _,_ => false

theorem agrees_exact (a b : Catalog.Row) :
    agrees (some a) (some b) = true ↔ Catalog.compatibleRows a b := by
  have spec := Catalog.mismatch_spec a b
  cases h : Catalog.mismatch a b <;> rw [h] at spec
  · simp [agrees,h]; exact spec
  simp [agrees,h,Catalog.incompatible spec]

theorem pairwise (f : I → Option Catalog.Row) :
    consistent f ↔ ∀ i j, agrees (f i) (f j) = true := by
  constructor
  · rintro ⟨rows,done,ok⟩ i j
    rw [done i,done j,agrees_exact]
    exact ok i j
  intro valid
  have single (i) : ∃ a, f i = some a := by
    cases e : f i with
    | none =>
      have h := valid i i
      simp [e,agrees] at h
    | some a => exact ⟨a,rfl⟩
  refine ⟨fun i => (single i).choose,fun i => (single i).choose_spec,?_⟩
  intro i j
  have h := valid i j
  rw [(single i).choose_spec,(single j).choose_spec,agrees_exact] at h
  exact h

def compact (ids : List I) :=
  let rows := ids.map F
  rows.all (fun a => rows.all (agrees a))

theorem compact_exact (ids : List I) (cover : ∀ i, i ∈ ids) :
    compact zs held r ids = true ↔ solution zs held r := by
  rw [criterion,pairwise]
  simp only [compact,List.all_eq_true,List.mem_map]
  constructor
  · exact fun h i j => h _ ⟨i,cover i,rfl⟩ _ ⟨j,cover j,rfl⟩
  rintro h _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩
  exact h i j

end Desk
end Obligations.Audit.BookFill.Intake
