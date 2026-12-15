import Audit.BookSharedHistoryTests
namespace Obligations.Audit.BookSharedHistory
open BookSemantic BookUnified BookBeneficiary
variable {I : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def pool (xs : List (List Point)) := xs.bind id

theorem pooled (xs : List (List Point)) (start : xs ≠ [])
    (validRows : ∀ l ∈ xs, Trace ⟨0,0⟩ l) (d : Int) :
    d ∈ solutions (pool xs) ↔
      ∃ o, o.delta = d ∧ ∀ l ∈ xs, realizes (sample .author l) o := by
  rw [all_answers .author true false true true .simultaneous]
  constructor
  · rintro ⟨cert,_,_,_,f,⟨mono,h,_⟩,eq⟩
    refine ⟨unified f,?_,?_⟩
    · have range := (BookCoercion.verified_exact ..).mp cert
      change 50 - (f contribution : Int) = d
      rw [eq,burden,Int.toNat_of_nonneg (by omega)]
      omega
    intro l m
    apply assemble _ _ mono
    intro r hr
    apply h
    simp only [observations,sample,anchors,List.mem_cons] at hr
    simp only [pool,anchors,List.mem_cons,Consistency.Composition.member_bind]
    exact hr.imp_right (fun v => v.imp_right fun h => ⟨l,m,h⟩)
  rintro ⟨o,rfl,good⟩
  obtain ⟨l,m⟩ : ∃ l, l ∈ xs := by
    cases xs with
    | nil => contradiction
    | cons l ls => exact ⟨l,.head _⟩
  have g := good l m
  have mono := (read _ _ g).1
  have rows : extendsRows o.share (anchors 450 50 (pool xs)) := by
    intro r hr
    simp only [anchors,pool,List.mem_cons,Consistency.Composition.member_bind] at hr
    rcases hr with e|e|⟨z,h,k⟩
    · exact (read _ _ g).2 r (by simp [observations,anchors,e])
    · exact (read _ _ g).2 r (by simp [observations,anchors,e])
    · exact (read _ _ (good z h)).2 r (List.Mem.tail _ (.tail _ k))
  have split : o.delta + (o.share contribution : Int) = 50 :=
    g.2 .split .combined 50 ⟨rfl,rfl⟩
  have eq : o.share contribution = burden o.delta := by
    unfold burden
    rw [show 50 - o.delta = (o.share contribution : Int) by omega]
    simp
  have bank := g.1.2.1
  rw [eq] at bank
  refine ⟨g.1.1,bank,⟨?_,?_⟩,?_,o.share,⟨mono,rows,admissible _ _ _ _ mono rows⟩,eq⟩
  · simp [BookRecourse.explains]
  · exact Nat.le_refl 420
  intro r hr
  obtain ⟨z,h,k⟩ := (Consistency.Composition.member_bind id xs r).mp hr
  exact (valid _ (validRows z h)).1 r k

end Obligations.Audit.BookSharedHistory
