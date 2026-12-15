import Audit.BookVersionsCache
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)
local notation "Rows" => menus docs link
local notation "Conn" => fun i j k => link i j k = true

def axes : List Axis := [.award,.bank,.gross,.net]
def keys (ids : List I) := ids.bind fun i => axes.map (fun k => (i,k))

variable (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "Ks" => keys ids

theorem covers (all : ∀ i, i ∈ ids) (k : Cell I) : k ∈ keys ids := by
  obtain ⟨i,k⟩ := k
  exact (Composition.member_bind ..).mpr ⟨i,all i,List.mem_map.mpr ⟨k,by cases k <;> simp [axes],rfl⟩⟩

def check := fastScan ids Ks Rows

theorem checked (all : ∀ i, i ∈ ids) : check docs link ids = true ↔ BookPropagation.live Rows := by
  rw [check,fast_eq,scan_exact ids Ks Rows all (covers ids all)]

theorem check_exact (all : ∀ i, i ∈ ids) :
    check docs link ids = true ↔ ∃ x, consistent docs (Conn) x :=
  (checked docs link ids all).trans (exact_live docs link)

variable (ds : I → Identity.Case String P r) (tie : I → I → Topic → Prop)
local notation "Actual" => linkedTopic ds tie
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits String P) → Prop)

theorem versions105 (des : ∀ i, Describes (ds i) (docs i))
    (linked : ∀ i j k, link i j k = true ↔ linkedTopic ds tie i j k) :
    JointlyRealizable (family ds tie) ↔ BookPropagation.live Rows := by
  have eq : (Conn) = linkedTopic ds tie :=
    funext fun i => funext fun j => funext fun k => propext (linked i j k)
  rw [family_exact,choices docs ds tie des,exact_live,eq]

theorem check105 (all : ∀ i, i ∈ ids) (des : ∀ i, Describes (ds i) (docs i))
    (linked : ∀ i j k, link i j k = true ↔ linkedTopic ds tie i j k) :
    check docs link ids = true ↔ JointlyRealizable (family ds tie) :=
  (checked docs link ids all).trans (versions105 docs link ds tie des linked).symm

theorem all_scopes (all : ∀ i, i ∈ ids) (des : ∀ i, Describes (ds i) (docs i))
    (linked : ∀ i j k, link i j k = true ↔ linkedTopic ds tie i j k)
    (used : ∃ h, scope h) :
    JointlyRealizable (simultaneous105 ds edge scope tie) ↔
      check docs link ids = true ∧ worldRanges ds edge scope := by
  rw [joint105 docs link ds tie edge scope des linked used,checked docs link ids all]

end Obligations.Audit.BookFill.Versions
