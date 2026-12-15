import Audit.BookPaymentLedger

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PartialPerformanceConsistency (Outcome)
open LocalVariants (validUse)
variable {J : Type} [DecidableEq J]

variable (rs : J → Record)
def ready := ∀ j, valid (rs j).file

def scope (a : Assessment Unit Unit) :=
  ready rs ∧ a.knownThrough.before a.cut = false ∧ ∀ j,
    a.cut.before (rs j).file.cut = false ∧ a.knownThrough.before (rs j).file.known = false

variable (ok : ready rs) (a : Assessment Unit Profile)

theorem correct_inputs (i : J × Tag) : validUse (row (refs rs) (book rs) i) a := by
  obtain ⟨j,t⟩ := i
  have h := ok j
  intro _
  constructor
  · cases t with
    | timing => exact dated_ok _ h
    | allocation | discharge => exact h
    | origin | partialOffer => exact h.1
  · intro x y _ _ eq
    cases t <;> change x = y at eq <;> rw [eq]

def answers (vs : J → Side → Outcome) :=
  ∀ j s, Witness partialOffer (offer (rs j) s) (vs j s)

theorem choose : ∃ vs, answers rs vs := by
  exact Classical.axiomOfChoice fun j => Classical.axiomOfChoice fun s =>
    PartialPerformanceConsistency.partialOffer_realizable (offer (rs j) s) (ok j).1

theorem assemble (vs : J → Side → Outcome) (w : answers rs vs) (i : J × Tag) :
    let s := index (refs rs) i
    ∃ x, assigned rs vs s = some x ∧
      Witness (localAt (refs rs) (book rs) s).model (inputs (refs rs) (book rs) a s) x ∧
      ParagraphFields.extendsReport (shared rs vs) ((book rs).write i x) := by
  obtain ⟨j,t⟩ := i
  obtain ⟨time,allocation,settlement,_⟩ := posted _ (ok j) (rs j).payment (rs j).run
  cases t with
  | timing => exact ⟨_,rfl,time,extend _ _ j _ (allocation_ok _ _)⟩
  | allocation => exact ⟨_,rfl,allocation,extend _ _ j _ (allocation_ok _ _)⟩
  | discharge => exact ⟨_,rfl,settlement,extend _ _ j _ (discharge_ok _ _)⟩
  | origin s | partialOffer s => exact ⟨_,rfl,w j s,extend _ _ j _ (offer_ok _ _ s)⟩

theorem registry_joint (domain : Assessment Unit Profile → Prop)
    (admissible : ∀ t, domain t → ready rs) :
    JointlyRealizable (registry (refs rs) (plan rs) domain) := by
  intro t h
  have valid := admissible t h
  obtain ⟨vs,w⟩ := choose rs valid
  apply (IdentityCompact.whole (refs rs) (book rs) t domain).mpr
  exact ⟨shared rs vs,assigned rs vs,fun i _ _ => assemble rs valid t vs w i⟩

theorem works (r : Profile) :
    BookReadings.works (refs rs) (plan rs) (scope rs) r :=
  ⟨fun _ h => correct_inputs rs h.1 _,registry_joint rs _ (fun _ h => h.1.1)⟩

end Obligations.Audit.BookPayments
