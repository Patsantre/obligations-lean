import Audit.BookRevisitArchive
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def sample : List (RecoveryLine Nat) :=
  [⟨⟨1,0⟩,0,1,1⟩,⟨⟨1,1⟩,1,2,2⟩,⟨⟨1,2⟩,2,1,1⟩]
def start : List (Row Nat) := [⟨⟨2,1⟩,.principal,none,1⟩]
def reports : List (Notice Nat) :=
  [⟨⟨3,1⟩,⟨5,1⟩,.principal,0,1⟩,⟨⟨4,1⟩,⟨6,1⟩,.principal,1,1⟩]
def record (day : Nat) := view start ⟨4,2⟩ ⟨day,1⟩ reports
def initial := allocate sample start
def noneHeld := fun _ : Nat => false
def secondShare (p : List (Posting Nat)) := used p ⟨2,1⟩ 1

theorem paths_differ :
    record 4 = start ∧
    (reconsider sample (record 6) noneHeld initial).map secondShare = some 0 ∧
    (follow sample (record 6) noneHeld [record 5] initial).map secondShare = some 1 :=
  ⟨rfl,rfl,rfl⟩

theorem initial_ok : Legal sample start initial :=
  sound _ _ (by decide)

theorem alternatives :
    ∃ p q, Legal sample (record 6) p ∧ Legal sample (record 6) q ∧
      secondShare p = 0 ∧ secondShare q = 1 := by
  have h : refines start (record 6) := onset .. 
  have x : increasing start [record 5] (record 6) :=
    ⟨onset ..,grows start ⟨4,2⟩ ⟨5,1⟩ ⟨6,1⟩ (by decide) reports⟩
  have a := paths_differ.2.1
  have b := paths_differ.2.2
  cases e : reconsider sample (record 6) noneHeld initial <;> rw [e] at a
  · cases a
  cases g : follow sample (record 6) noneHeld [record 5] initial <;> rw [g] at b
  · cases b
  exact ⟨_,_,(sound_result _ _ _ _ _ _ h initial_ok e).1,
    (final_sound _ _ _ _ _ _ _ x initial_ok g).1,Option.some.inj a,Option.some.inj b⟩

end Obligations.Audit.BookRevisit
