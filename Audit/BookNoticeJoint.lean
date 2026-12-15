import Audit.BookNoticeCases
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Origin
variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => fun i => updated (certified ds f i)
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties S)

noncomputable def fromDocument (i : I) :=
  let b := certified ds f i
  atMove (document b.source.p (initial b.source.p b.deal b.order b.data) b.deal b.source.cut b.facts)

def encoded (v : Option (ClaimTransferConsistency.Result P)) : Identity.Reply :=
  ⟨resaleRoot,transferArgs String P,v⟩

private theorem inner_eq {α : Type _} {β : α → Type _} {i j : α} {x : β i} {y : β j}
    (h : (⟨i,x⟩ : Sigma β) = ⟨j,y⟩) : HEq x y := by
  cases h
  rfl

theorem encoded_inj (v w : Option (ClaimTransferConsistency.Result P)) :
    encoded v = encoded w → v = w := by
  intro h
  unfold encoded at h
  have one := eq_of_heq (inner_eq h)
  have two := inner_eq one
  exact eq_of_heq two

def enforce (v : I → Option (ClaimTransferConsistency.Result P)) :=
  { M with possible := fun u y => (M).possible u y ∧
      ∀ k : Point H, reply ((C) k.2) (y k) resaleRoot = encoded (v k.2) }

theorem document_reply (u : Assessment (Point H → Lawsuits String P) Profile)
    (y : Portfolio.Answers (fun i => planOf (copies C H i))) (w : Witness M u y)
    (k : Point H) : reply ((C) k.2) (y k) resaleRoot = encoded (fromDocument ds f k.2) := by
  have full : Witness (Portfolio.combined (fun i => planOf (copies C H i)) (within (links C) H)
      (fun h => h = localHistory H)) u y := ⟨w.1.1.1,w.2⟩
  have one := ((Portfolio.witness_iff ..).mp full).2 k
  exact (certified_reply ds f k.2 (u.history k) (y k) one).trans
    (congrArg encoded (certified ds f k.2).signed.symm)

theorem document_exact (v : I → Option (ClaimTransferConsistency.Result P)) :
    JointlyRealizable (enforce ds f v) ↔ v = fromDocument ds f := by
  constructor
  · intro h
    let u : Assessment (Point H → Lawsuits String P) Profile :=
      ⟨localHistory H,⟨0,0⟩,⟨0,0⟩,sarbash⟩
    obtain ⟨y,⟨base,hit⟩,sat⟩ := h u ⟨rfl,rfl⟩
    funext i
    let k : Point H := (⟨_,Events.empty C⟩,i)
    exact encoded_inj _ _ ((hit k).symm.trans (document_reply ds f u y ⟨base,sat⟩ k))
  rintro rfl u ok
  have real : JointlyRealizable M := certified105 ds f
  obtain ⟨y,w⟩ := real u ok
  exact ⟨y,⟨w.1,document_reply ds f u y w⟩,w.2⟩

end Obligations.Audit.BookFill.Sales.Timed
