import Audit.BookApportionExample
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

def options (p : String) (f : Allocation) (c : Amounts) (j : String) (ks : List String)
    (r : Line) (rs : Book) :=
  (upto (min (c j) (f r.key))).filter fun n =>
    decide (total p (atKey f) (r::rs) ≤ sum c (j::ks) ∧ f r.key ≤ n + sum c ks)

theorem options_exact (p : String) (f : Allocation) (c : Amounts) (j : String) (ks : List String)
    (r : Line) (rs : Book) (sep : Separate (r::rs)) (pool : r.body.pool = p)
    (hd : distinct (j::ks)) (n : Nat) :
    n ∈ options p f c j ks r rs ↔ ∃ m, fits p f c (j::ks) (r::rs) m ∧ m r.key j = n := by
  rw [options,List.mem_filter,decide_eq_true_eq,upto_exact,pin_exact _ _ _ _ _ _ _ sep pool hd]
  omega

theorem sample_options (n : Nat) :
    n ∈ options "цена" (split 140 100) (remaining sample) "I" ["II"] (left none) [right none] ↔
    ∃ g f u v, instance105 g f u v ∧ v "цена" "A" "I" = n := by
  rw [options,List.mem_filter,decide_eq_true_eq,upto_exact,interval105]
  change (n ≤ 110 ∧ 240 ≤ 240 ∧ 140 ≤ n + 130) ↔ _
  omega

end Obligations.Audit.BookApportion
