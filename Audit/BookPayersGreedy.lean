import Audit.BookPayersBuild
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


theorem unobserved (zs : List (Slice K)) (a : Moment)
    (h : ∀ r ∈ zs.map Prod.fst, a.before r.atTime = true) :
    seen zs a = 0 := by
  induction zs with
  | nil => rfl
  | cons r rs ih =>
    have e := h _ (.head _)
    have k := ih (fun b m => h _ (.tail _ m))
    simp [seen,e] at k ⊢
    exact k

theorem buildAt (target : Moment → Nat) (zs : List (Slice K)) (ord : Ordered (zs.map Prod.fst))
    (law : funded zs) (a b : Nat) (le : a ≤ b)
    (matchesAt : ∀ r ∈ zs, a + seen zs r.1.atTime = target r.1.atTime)
    (limit : ∀ r ∈ zs, b ≤ target r.1.atTime) (room : b ≤ a+seen zs t) :
    b + seen (assign target (zs.map Prod.fst) b) t = a + seen zs t := by
  induction zs generalizing a b with
  | nil => change b + 0 = a + 0;change b ≤ a + 0 at room;omega
  | cons r rs ih =>
    rw [List.map_cons,Ordered] at ord
    cases e : t.before r.1.atTime with
    | true =>
      have absent : ∀ q ∈ (r::rs).map Prod.fst, t.before q.atTime = true := by
        intro q m
        rcases List.mem_cons.mp m with rfl|m
        · exact e
        have l := ord.1 q m
        simp [Surety.Moment.before] at e l ⊢;omega
      have z := unobserved _ _ absent
      have k := unobserved (assign target ((r::rs).map Prod.fst) b) t
        (by rw [(built _ _ _).1];exact absent)
      omega
    | false =>
      let y := tranche r.1 (target r.1.atTime-b)
      have head := matchesAt r (.head _)
      have part : a+r.2 ≤ target r.1.atTime := by
        simp [seen,Surety.Moment.before] at head;omega
      have l : a+r.2 ≤ b+y ∧ b+y ≤ target r.1.atTime :=
        delta r a b _ (law.1 _ (.head _)) (law.2 _ (.head _)) le part (limit _ (.head _))
      have next (q : Slice K) (m : q ∈ rs) : q.1.atTime.before r.1.atTime = false :=
        ord.1 _ (List.mem_map_of_mem _ m)
      have ok : funded rs := ⟨fun q m => law.1 _ (.tail _ m),fun q m => law.2 _ (.tail _ m)⟩
      have link (q : Slice K) (m : q ∈ rs) : a+r.2+seen rs q.1.atTime = target q.1.atTime := by
        have g := matchesAt _ (.tail _ m)
        simpa [seen,next q m,Nat.add_assoc] using g
      have hi (q : Slice K) (m : q ∈ rs) : b+y ≤ target q.1.atTime := by
        have g := matchesAt _ (.tail _ m)
        have j := monotoneSeen (r::rs) _ _ (next q m)
        omega
      have tail : b+y ≤ a+r.2+seen rs t := by
        have j := monotoneSeen (r::rs) _ _ e
        have k : seen (r::rs) t = r.2 + seen rs t := by simp [seen,e]
        omega
      have g := ih ord.2 ok _ _ l.1 link hi tail
      rw [List.map_cons,assign]
      simp only [seen,List.foldr,e,Bool.false_eq_true,if_false] at g ⊢
      simpa [y,Nat.add_assoc] using g

end Obligations.Audit.BookPayers
