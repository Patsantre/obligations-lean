import Audit.BookClaimChannelScale
namespace Obligations.Audit.BookClaimMixedScale
open BookClaimMixed BookClaimMixedRun BookClaimChannelScale BookClaimScale
open BookClaimMixedLedger BookClaimDivision BookClaimJournal
open BookClaimCession (Letter)
open BookClaimChannelsAccount (informed)
open BookClaimChannels (legal finish)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 5000000

def expand (k : Nat) (m : Book) : Book :=
  ⟨m.rs.map (magnify k),m.us.map (magnify k),m.xs.map (enlarge k),m.ys.map (enlarge k)⟩
theorem add (k : Nat) (xs : List Line) :
    (sums (xs.map (enlarge k))).share.first = k*(sums xs).share.first := by
  induction xs with
  | nil => simp [sums]
  | cons x xs ih =>
    change k*x.share.first + (sums (xs.map (enlarge k))).share.first = k*(x.share.first+_)
    rw [ih,Nat.mul_add]

variable (k : Nat) (b : Amounts) (a z : Nat) (xs : List Line)
theorem cutAt : cut (scale k b) (k*a) (k*z) (xs.map (enlarge k)) = stretch k (cut b a z xs) := by
  unfold cut
  rw [scaled_final]
  simp only [add,stretch,scale,Nat.mul_add,Nat.mul_sub_left_distrib]

theorem bounds (pos : 0 < k) :
    valid (scale k b) (k*a) (k*z) (xs.map (enlarge k)) ↔ valid b a z xs := by
  have eq (x y : Nat) : k*x ≤ k*y ↔ x ≤ y := ⟨fun h => Nat.le_of_mul_le_mul_left h pos,Nat.mul_le_mul_left _⟩
  simp only [valid,add,scale,←Nat.mul_sub_left_distrib,←Nat.mul_add,
    eq]

variable (buyer : String) (n : Letter) (rs us : List Row)
theorem priorAt (v : prior buyer n rs) : prior buyer n (rs.map (magnify k)) := by
  intro r m
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  exact v t h

theorem afterAt (w : informed buyer n us) : informed buyer n (us.map (magnify k)) := by
  intro r m
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  exact w t h

theorem build (le : a ≤ b.first) (v : prior buyer n rs) (w : informed buyer n us)
    (p : follows b rs xs) (h : valid b a z xs) (ys : List Line)
    (q : legal (cut b a z xs) us ys) :
    audit buyer n b a (rs ++ us) z ⟨rs,us,xs,ys⟩ :=
  ⟨rfl,v,w,p,(BookClaimChannelsSplit.split_iff ..).mp q,
   (ledger _ _ _ _ _ _ _ _ _ le p v w q).mpr h,balance _ _ _ _ _ _ _ _ _ le p v w q h⟩

theorem refineAt (pos : 0 < k) (le : a ≤ b.first) (m : Book)
    (h : audit buyer n b a rs z m) :
    audit buyer n (scale k b) (k*a) (rs.map (magnify k)) (k*z) (expand k m) := by
  obtain ⟨rfl,v,w,p,t,u,_⟩ := h
  have q := (BookClaimChannelsSplit.split_iff ..).mpr t
  have good := (ledger _ _ _ _ _ _ _ _ _ le p v w q).mp u
  rw [List.map_append]
  apply build (scale k b) (k*a) (k*z) _ buyer n _ _ (Nat.mul_le_mul_left k le) (priorAt _ _ _ _ v)
    (afterAt _ _ _ _ w) (scaled k _ _ _ p) ((bounds _ _ _ _ _ pos).mpr good)
  rw [cutAt]
  exact BookClaimChannelScale.lift k _ _ _ q

def last (m : Book) := finish (cut b a z m.xs) m.us m.ys

theorem lastAt (m : Book) :
    last (scale k b) (k*a) (k*z) (expand k m) = stretch k (last b a z m) := by
  simp only [last,expand,cutAt,finishAt]

end Obligations.Audit.BookClaimMixedScale
