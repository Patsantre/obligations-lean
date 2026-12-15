import Audit.BookRevisitHold
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def stitch : List (Posting K) → List (Posting K) → List (Posting K)
  | p::xs,q::ys => ⟨p.row,fun k => keep lock p.share k + q.share k⟩ :: stitch xs ys
  | _,_ => []

theorem stitched (ks : List K)
    (valid : accounts ks (ps.map Posting.row) ps)
    (fits : accounts ks (ps.map (residue lock ks)) qs)
    (no : ∀ k, lock k = true → ∀ q ∈ qs, q.share k = 0) :
    let rs := stitch lock ps qs
    accounts ks (ps.map Posting.row) rs ∧ preserves lock ps rs ∧
      ∀ a k, used rs a k = keep lock (used ps a) k + used qs a k := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [stitch,accounts,preserves,used,keep]
    | cons q qs => cases fits.1
  | cons p ps ih =>
    cases qs with
    | nil => cases fits.1
    | cons q qs =>
      have e := List.cons.inj fits.1
      have eq : q.row = residue lock ks p := e.1
      have time : q.row.atTime = p.row.atTime := by rw [eq];rfl
      obtain ⟨⟨rows,ok⟩,saved,usedTail⟩ := ih qs
        ⟨rfl,fun a m => valid.2 a (.tail _ m)⟩
        ⟨e.2,fun a m => fits.2 a (.tail _ m)⟩
        (fun k z a m => no k z a (.tail _ m))
      refine ⟨⟨by simp [stitch,rows],?_⟩,?_,?_⟩
      · intro a m
        rcases List.mem_cons.mp m with rfl|m
        · have head := valid.2 p (.head _)
          have other := fits.2 q (.head _)
          constructor
          · change sum (fun k => keep lock p.share k + q.share k) ks = p.row.amount
            rw [add,other.1,eq]
            exact (partition lock ks p.share).trans head.1
          intro k miss
          simp [keep,head.2 k miss,other.2 k miss]
        exact ok _ m
      · intro k lk
        have tail := saved k lk
        simp [BookPayers.extract,stitch,keep,lk,no k lk q (.head _)] at tail ⊢
        exact tail
      intro a k
      have g := usedTail a k
      cases h : lock k <;>
        simp [used,stitch,keep,h,time] at g ⊢ <;> split <;> omega

end Obligations.Audit.BookRevisit
