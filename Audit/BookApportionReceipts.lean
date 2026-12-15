import Audit.BookApportionJoint
namespace Obligations.Audit.BookApportion
open EvidenceCopies BookIndemnity
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookFill BookFill.Intake BookSetoffIntake BookPositive
open BookSemantic (Input)
variable {I K B T : Type} [DecidableEq B] [DecidableEq T]
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
variable (notes : Option I → Voucher) (accounts : Accounts)

theorem receipt (a : Accounts) (xs : Book) (f : Allocation) (p : String)
    (c : Amounts) (ks : List String) (m : Matrix) (h : settled a xs f)
    (s : fits p f c ks (compact xs) m) (r : Line) (mem : r ∈ xs) :
    sum (m r.key) ks = draw p f r ∧ sum (m r.key) ks ≤ r.body.paid := by
  obtain ⟨x,mx,e,b,_⟩ := covers xs h.1.1 r mem
  have eq := s.1 x mx
  unfold draw at *
  rw [e,b] at eq
  refine ⟨eq,?_⟩
  rw [eq]
  split
  · exact Nat.le_trans (h.2.1 r mem).1 (h.1.2.1 r mem).2.2.2.1
  exact Nat.zero_le _

theorem unchanged (a : Accounts) (xs ys : Book) (f : Allocation) (p : String)
    (c : Amounts) (ks : List String) (m : Matrix) (h : settled a xs f)
    (eq : sameFiles xs ys) :
    fits p f c ks (compact xs) m ↔ fits p f c ks (compact ys) m := by
  have good := ((stable a eq f).mp h).1.1
  have e := compact_equiv eq h.1.1 good
  unfold sameFiles at e
  simp only [fits,e,invariant eq h.1.1 good]

theorem receipts105 (xs : Book) (rep : represents (read zs notes) xs)
    (old : Book) (ls : Schedule) (g f : Allocation) (u v : Tables)
    (ok : complete zs held keys docs a d notes accounts old ls xs g f u v) (i : Option I) :
    let r := read zs notes i
    let p := r.body.pool
    sum (v p r.key) (ls p).keys = f r.key ∧ sum (v p r.key) (ls p).keys ≤ r.body.paid := by
  have h := ((joint_iff _ _ _ _ _ _ _ _ _ rep f).mp ok.1.1).2
  have mem := (rep _).mpr ⟨i,rfl⟩
  have fit := (ok.2 _ ((BookPrior.joined ..).mpr (.inr mem))).2.2
  simpa [draw] using receipt _ _ _ _ _ _ _ h fit _ mem

end Obligations.Audit.BookApportion
