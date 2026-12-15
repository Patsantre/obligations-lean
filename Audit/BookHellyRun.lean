import Audit.BookHellySharp
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookBasis BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable {J : Type} (journal : J → Lawsuits String String)

variable (bounds : J → Bounds) (extra : J → Nat → Nat → Bool)
variable (a : J) (l : List J)
local notation "T" => test bounds extra
def peak := value (xCap bounds (pick (xCap bounds) a l)) (yCap bounds (pick (yCap bounds) a l))
def check := decide (12 ≤ xCap bounds (pick (xCap bounds) a l)) && (a::l).all fun i => (T) i (peak bounds a l)

theorem run105 (up : rising extra) :
    check bounds extra a l = true ↔ ∃ v,
      explains part objected intact yes seq .awaiting (T) journal (a::l) v := by
  rw [check,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]
  constructor
  · rintro ⟨lo,h⟩
    have mem : peak bounds a l ∈ space .awaiting := by
      rw [space_exact true false true true .deathFirst,contract,pending_range105]
      simp [admittedDifference,peak,value,xCap,yCap] at lo ⊢
      omega
    exact ⟨_,(candidates_exact ..).mp (List.mem_filter.mpr ⟨mem,List.all_eq_true.mpr h⟩)⟩
  rintro ⟨v,sc,g⟩
  have b := (space_exact part objected intact yes seq .awaiting v).mpr sc
  obtain ⟨mi,x⟩ := minimum (xCap bounds) a l
  obtain ⟨mj,y⟩ := minimum (yCap bounds) a l
  have ok (k) (m : k ∈ a::l) : accepts .awaiting (T) k (peak bounds a l) := top bounds extra up _ _ k
    ⟨v,⟨b,(g _ mi).1⟩,⟨b,(g _ mj).1⟩,b,(g k m).1⟩ (x k m) (y k m)
  exact ⟨((exact_value ..).mp (ok _ mi)).1,fun k m => (ok k m).2⟩

end Obligations.Audit.BookHelly
