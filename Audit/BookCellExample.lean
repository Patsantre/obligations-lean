import Audit.BookCellJoint
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion
open BookSync (history freeze key file)
open BookPrior (earlier)

def scenario (past now : Rules) (g f : Allocation) (u v : Tables) :=
  admissible (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive (fun _ => sample) past now current g f u v

def allowed (past now : Rules) (n : Nat) :=
  past "цена" "C" "I" 50 = true ∧ past "цена" "C" "II" 0 = true ∧
  now "цена" "A" "I" n = true ∧ now "цена" "A" "II" (140-n) = true ∧
  now "цена" "B" "I" (110-n) = true ∧ now "цена" "B" "II" (n-10) = true

theorem forced (g f : Allocation) (u v : Tables) (h : instance105 g f u v) :
    let n := v "цена" "A" "I"
    u "цена" "C" "I" = 50 ∧ u "цена" "C" "II" = 0 ∧
    v "цена" "A" "II" = 140-n ∧ v "цена" "B" "I" = 110-n ∧ v "цена" "B" "II" = n-10 := by
  have q : claim 20 50 (some 140) (some 100) f := h.1.1
  obtain ⟨_,_,x,y⟩ := (pair_law ..).mp q
  have fa := x 140 rfl
  have fb := y 100 rfl
  have b : splitBoth "цена" sample archive current g f (u "цена") (v "цена") :=
    (h.2 (earlier 50) (.head _)).2
  have rep : represents (read (BookCaseKey.second 15) notes) current :=
    entries_exact _ _ [()] (by intros; simp)
  have prior (j) (m : j ∈ sample.keys) :=
    (bounds105 _ _ _ _ _ _ _ _ _ _ _ rep g f u v h (earlier 50) (.head _) j m).1
  have ca := prior "I" (.head _)
  have cb := prior "II" (.tail _ (.head _))
  change u "цена" "C" "I" + 0 = 50 at ca
  change u "цена" "C" "II" + 0 = 0 at cb
  have z := b.2
  unfold current at z
  rw [canonical] at z
  have ra := z.1 _ (.head _)
  have rb := z.1 _ (.tail _ (.head _))
  have ci := z.2 "I" (.head _)
  have cj := z.2 "II" (.tail _ (.head _))
  change v "цена" "A" "I" + (v "цена" "A" "II" + 0) = f "A" at ra
  change v "цена" "B" "I" + (v "цена" "B" "II" + 0) = f "B" at rb
  change v "цена" "A" "I" + (v "цена" "B" "I" + 0) ≤ 110 at ci
  change v "цена" "A" "II" + (v "цена" "B" "II" + 0) ≤ 130 at cj
  rw [fa] at ra
  rw [fb] at rb
  dsimp only
  omega

theorem reduce (past now : Rules) (g f : Allocation) (u v : Tables) (h : instance105 g f u v) :
    scenario past now g f u v ↔ allowed past now (v "цена" "A" "I") := by
  obtain ⟨a,b,c,d,e⟩ := forced _ _ _ _ h
  have pool (p) : live (archive ++ current) p ↔ p = "цена" := by
    change (∃ r ∈ [earlier 50,left (some 140),right (some 100)], r.body.pool = p) ↔ _
    constructor
    · rintro ⟨r,m,rfl⟩
      simp at m
      rcases m with rfl|rfl|rfl <;> rfl
    rintro rfl
    exact ⟨_,.head _,rfl⟩
  have one : compact archive = [earlier 50] := rfl
  have twoRows : compact current = [left (some 140),right (some 100)] := canonical _ _
  unfold scenario admissible
  unfold instance105 at h
  rw [and_iff_right h]
  simp only [pool,one,twoRows]
  simp [guarded,sample,two,earlier,left,right,allowed,a,b,c,d,e,and_assoc]

end Obligations.Audit.BookCell
