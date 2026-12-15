import Audit.BookCellPlan
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion

variable (p : String) (a : Policy) (ks : List String)

def solve : Book → Amounts → Nat → Bool
  | [],_,t => decide (t = 0)
  | r::rs,c,t =>
    (range (max (lo p r) (t - total p (hi p) rs))
      (min (min t (hi p r)) (t - total p (lo p) rs))).any fun n =>
        row c (rules p a r) ks n (fun x => solve rs (rest c x) (t-n))

theorem tail_bound (xs : Book) (c : Amounts) (t : Nat) (m : Matrix)
    (h : plan p a ks xs c t m) :
    total p (lo p) xs ≤ t ∧ t ≤ total p (hi p) xs := by
  rw [← h.2.1]
  exact ⟨monotone _ _ _ _ (fun r mem => (h.1 r mem).1),
    monotone _ _ _ _ (fun r mem => (h.1 r mem).2.1)⟩

theorem solve_exact (xs : Book) (sep : Separate xs) (hd : distinct ks) (c : Amounts) (t : Nat) :
    solve p a ks xs c t = true ↔ ∃ m, plan p a ks xs c t m := by
  induction xs generalizing c t with
  | nil =>
    simp only [solve,decide_eq_true_eq]
    exact ⟨fun h => ⟨fun _ _ => 0,by simp [plan,total,used,h]⟩,
      fun ⟨_,z⟩ => z.2.1.symm⟩
  | cons r rs ih =>
    have ext (n : Nat) (x y : Amounts) (e : ∀ j ∈ ks, x j = y j) :
        solve p a ks rs (rest c x) (t-n) = solve p a ks rs (rest c y) (t-n) := by
      apply Bool.eq_iff_iff.mpr
      rw [ih sep.2,ih sep.2]
      apply exists_congr
      intro m
      simp only [plan]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      apply forall_congr'
      intro j
      apply forall_congr'
      intro mem
      rw [rest,rest,e j mem]
    simp only [solve,List.any_eq_true,range_exact,row_exact _ _ _ hd _ _ (ext _),ih sep.2]
    constructor
    · rintro ⟨n,⟨l,b⟩,x,h,m,ok⟩
      refine ⟨put r x m,(decompose ..).mpr ?_⟩
      have eq : put r x m r.key = x := if_pos rfl
      have s : charge ks (put r x m) r = n := by rw [charge,eq,h.1]
      rw [s,eq]
      exact ⟨by omega,by omega,h,(unchanged _ _ _ _ _ _ _ m x sep).mpr ok⟩
    rintro ⟨m,h⟩
    obtain ⟨l,b,legalRow,tail⟩ := (decompose ..).mp h
    have z := tail_bound _ _ _ _ _ _ _ tail
    exact ⟨_,⟨by omega,by omega⟩,_,legalRow,m,tail⟩

end Obligations.Audit.BookCell
