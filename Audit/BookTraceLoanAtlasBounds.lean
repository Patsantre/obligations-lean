import Audit.BookTraceLoanAtlasFreedom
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

namespace Atlas
open Versions.Catalog Identity

variable {J : Type} (u : J → Request) (p : J → Protected)

variable (js : List J)

def narrow (q : Request) : List J → Nat × Nat
  | [] => (minimum q,maximum q)
  | j :: rest =>
    let z := narrow q rest
    if fieldsOf (u j) = fieldsOf q then
      (max z.1 (p j).confirmed,min z.2 ((p j).confirmed + (p j).undecided))
    else z

theorem narrow_exact (q : Request) (n : Nat) :
    (narrow u p q js).1 ≤ n ∧ n ≤ (narrow u p q js).2 ↔
      minimum q ≤ n ∧ n ≤ maximum q ∧ ∀ j ∈ js, u j = q →
        (p j).confirmed ≤ n ∧ n ≤ (p j).confirmed + (p j).undecided := by
  induction js with
  | nil => simp [narrow]
  | cons i js ih =>
    rw [narrow]
    by_cases same : fieldsOf (u i) = fieldsOf q
    · have h := (fields_exact ..).mp same
      simp only [if_true,if_pos same,Nat.max_le,Nat.le_min,List.forall_mem_cons,h,true_implies]
      constructor
      · rintro ⟨⟨a,b⟩,c,d⟩
        obtain ⟨lo,hi,rest⟩ := ih.mp ⟨a,c⟩
        exact ⟨lo,hi,⟨b,d⟩,rest⟩
      rintro ⟨lo,hi,⟨b,d⟩,rest⟩
      obtain ⟨a,c⟩ := ih.mpr ⟨lo,hi,rest⟩
      exact ⟨⟨a,b⟩,c,d⟩
    have ne := mt (fields_exact ..).mpr same
    simpa [same,List.forall_mem_cons,ne] using ih

def bounds (q : Request) := narrow u p q js

theorem bounds_exact (cover : ∀ j, j ∈ js) (q : Request) (n : Nat) :
    (bounds u p js q).1 ≤ n ∧ n ≤ (bounds u p js q).2 ↔ allowed u p q n := by
  rw [bounds,narrow_exact]
  exact ⟨fun h => ⟨h.1,h.2.1,fun j => h.2.2 j (cover j)⟩,
    fun h => ⟨h.1,h.2.1,fun j _ => h.2.2 j⟩⟩

def check := js.all fun i => js.all fun j =>
  decide (fieldsOf (u i) = fieldsOf (u j) → floorAt (u i) (p i) ≤ ceilingAt (u j) (p j))

theorem check_exact (cover : ∀ j, j ∈ js) :
    check u p js = true ↔ compatibleClaims (fun _ => ()) u p := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,fields_exact,compatibleClaims]
  exact ⟨fun h i j _ => h i (cover i) j (cover j),fun h i _ j _ => h i j trivial⟩
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
