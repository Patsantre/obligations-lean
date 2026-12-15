import Audit.BookClaimMonotone
namespace Obligations.Audit.BookClaimRational
open BookClaimMixed BookClaimMixedRun BookClaimMixedScale BookClaimScale
open BookClaimDivision BookClaimJournal BookClaimMixedLedger
open BookClaimCession (Letter)
open BookClaimChannelsAccount (informed)
open BookClaimChannels (State legal finish)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 5000000

structure Data where
  b : Amounts
  a : Nat
  buyer : String
  n : Letter
  rs : List Row
  us : List Row
  xs : List Line
  le : a ≤ b.first
  early : prior buyer n rs
  late : informed buyer n us
  pre : follows b rs xs
  orders : known us

namespace Data
variable (d : Data)
def low := (sums d.xs).share.first - (d.b.first-d.a)
def high := min d.a (sums d.xs).share.first

theorem ordered : d.low ≤ d.high := by
  have a := (conservation _ _ _ d.pre).1
  unfold low high
  omega

def start (k z : Nat) := cut (scale k d.b) (k*d.a) z (d.xs.map (enlarge k))
def entry (k : Nat) (ys : List Line) : Book :=
  ⟨d.rs.map (magnify k),d.us.map (magnify k),d.xs.map (enlarge k),ys⟩
def run (k z : Nat) (ys : List Line) :=
  audit d.buyer d.n (scale k d.b) (k*d.a) ((d.rs ++ d.us).map (magnify k)) z (d.entry k ys)
def outcome (k z : Nat) (ys : List Line) := finish (d.start k z) (d.us.map (magnify k)) ys

theorem window (k z : Nat) :
    valid (scale k d.b) (k*d.a) z (d.xs.map (enlarge k)) ↔
    k*d.low ≤ z ∧ z ≤ k*d.high := by
  simp only [valid,low,high,add,scale,Nat.mul_sub_left_distrib,←Nat.mul_min_mul_left]
  omega

theorem run_iff (k z : Nat) (ys : List Line) :
    d.run k z ys ↔ (k*d.low ≤ z ∧ z ≤ k*d.high) ∧
      legal (d.start k z) (d.us.map (magnify k)) ys := by
  have h := scaled k _ _ _ d.pre
  have v := priorAt k _ _ _ d.early
  have w := afterAt k _ _ _ d.late
  have le : k*d.a ≤ (scale k d.b).first := Nat.mul_le_mul_left _ d.le
  rw [←window]
  constructor
  · rintro ⟨_,_,_,_,t,g,_⟩
    have q := (BookClaimChannelsSplit.split_iff ..).mpr t
    exact ⟨(ledger _ _ _ _ _ _ _ _ _ le h v w q).mp g,q⟩
  rintro ⟨u,q⟩
  unfold run
  rw [List.map_append]
  exact build _ _ _ _ _ _ _ _ le v w h u ys q

theorem complete (k z : Nat) (m : Book) (h : audit d.buyer d.n (scale k d.b) (k*d.a)
    ((d.rs ++ d.us).map (magnify k)) z m) : m = d.entry k m.ys := by
  obtain ⟨eq,v,w,p,_⟩ := h
  have u := BookClaimMixedDate.unique d.buyer d.n _ _ v w
  rw [←eq,List.map_append,BookClaimMixedDate.unique _ _ _ _ (priorAt k _ _ _ d.early)
    (afterAt k _ _ _ d.late)] at u
  obtain ⟨r,s⟩ := Prod.mk.inj u
  rw [←r] at p
  have a := Except.ok.inj (((BookClaimJournal.run_iff ..).mpr p).symm.trans
    ((BookClaimJournal.run_iff ..).mpr (scaled k _ _ _ d.pre)))
  unfold entry
  rw [r,s,←a]

def possible (n r : Nat) :=
  0 < r ∧ ∃ k z ys, 0 < k ∧ r*z = k*n ∧ d.run k z ys

theorem lift (k z : Nat) (h : k*d.low ≤ z ∧ z ≤ k*d.high) :
    ∃ l ys, 0 < l ∧ d.run (l*k) (l*z) ys := by
  have ok : known (d.us.map (magnify k)) := by
    intro r m
    obtain ⟨s,v,rfl⟩ := List.mem_map.mp m
    exact d.orders s v
  obtain ⟨l,pos,ys,q⟩ := BookClaimChannelScale.enough _ (d.start k z) _ rfl ok
  refine ⟨l,ys,pos,(run_iff ..).mpr ⟨?_,?_⟩⟩
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_le_mul_left _ h.2⟩
  unfold start
  rw [←compose,Nat.mul_assoc,←twice]
  have twiceL : d.xs.map (enlarge (l*k)) = (d.xs.map (enlarge k)).map (enlarge l) := by
    simp only [List.map_map]
    have same : enlarge l ∘ enlarge k = enlarge (l*k) := by
      funext x
      simp [enlarge,compose,Nat.mul_assoc]
    rw [same]
  rw [twiceL,cutAt]
  exact q

theorem interval (n r : Nat) :
    d.possible n r ↔ 0 < r ∧ r*d.low ≤ n ∧ n ≤ r*d.high := by
  constructor
  · rintro ⟨pos,k,z,ys,p,e,g⟩
    obtain ⟨⟨a,b⟩,_⟩ := (run_iff ..).mp g
    have x := Nat.mul_le_mul_left r a
    have y := Nat.mul_le_mul_left r b
    rw [e,Nat.mul_left_comm r k] at x y
    exact ⟨pos,Nat.le_of_mul_le_mul_left x p,Nat.le_of_mul_le_mul_left y p⟩
  rintro ⟨pos,h⟩
  obtain ⟨l,ys,p,q⟩ := d.lift r n h
  exact ⟨pos,l*r,l*n,ys,Nat.mul_pos p pos,by rw [Nat.mul_left_comm,Nat.mul_assoc],q⟩
end Data

end Obligations.Audit.BookClaimRational
