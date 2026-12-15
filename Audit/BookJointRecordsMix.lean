import Audit.BookJointRecordsModel
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {h : Dossier} {c : Context} {u v : Outcome}

def moneySide : Record → Bool
  | .credit .. | .remaining .. | .stage .. => false
  | _ => true

def interval : Record → Bool
  | .credit .. | .remaining .. => true
  | _ => false

def rectangular (h : Dossier) :=
  ∀ w ∈ h.versions, ∀ z ∈ h.versions, (w.1,z.2) ∈ h.versions

def combine (u v : Outcome) : Outcome :=
  ⟨(u.version.1,v.version.2),⟨v.answer.multiplier,u.answer.category,v.answer.result⟩⟩

theorem combine105 (rect : rectangular h) (a : possible h c u) (b : possible h c v) :
    possible h c (combine u v) := by
  obtain ⟨_,k,stage,live,ok,_⟩ := (refined105 ..).mp a.1.2
  obtain ⟨pos,_,_,_,_,fin⟩ := (refined105 ..).mp b.1.2
  have g : valid h c (combine u v) := by
    refine ⟨rect _ a.1.1 _ b.1.1,(refined105 ..).mpr ⟨pos,k,stage,live,ok,fin⟩⟩
  exact ⟨g,linked105 _ _ _ g⟩

theorem combineTest (q : Record) :
    accepts h q (combine u v) = if moneySide q then accepts h q v else accepts h q u := by
  cases q <;> rfl

theorem inside105 (q : Record) (i : interval q = true) (z : Outcome)
    (lo : u.version.1 ≤ z.version.1) (hi : z.version.1 ≤ v.version.1)
    (a : accepts h q u = true) (b : accepts h q v = true) :
    accepts h q z = true := by
  cases q <;> simp only [interval,accepts,decide_eq_true_eq,BookEarlySale.due_eq] at i a b ⊢ <;>
    first | contradiction | omega

theorem both (p : Pair) (s : Side) (versions : h.versions = variants p s) :
    rectangular h := by
  intro w m z n
  rw [versions,BookLodgeScale.member] at m n ⊢
  exact ⟨m.1,n.2⟩

end Obligations.Audit.BookJointRecords
