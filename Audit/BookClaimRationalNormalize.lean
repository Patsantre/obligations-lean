import Audit.BookClaimRationalJoint
namespace Obligations.Audit.BookClaimRationalNormalize
open BookClaimRational BookClaimRationalOrder BookClaimRationalCheck
open BookClaimMixed BookClaimMixedRun BookClaimMixedScale BookClaimScale
open BookClaimDivision (Row Line)
open BookClaimCession (Letter)
open BookClaimChannelsAccount (informed)
open BookClaimMonotone (capacity)
open PaymentAllocation (Amounts)
set_option maxHeartbeats 6000000

variable (buyer : String) (n : Letter) (b : Amounts) (a : Nat) (rows : List Row)
def attainable (x : Bool) :=
  ∃ k z m, 0 < k ∧ audit buyer n (scale k b) (k*a) (rows.map (magnify k)) z m ∧
    (let t := last (scale k b) (k*a) z m
     t.held.first + t.acquired = 0 ↔ x = true)

theorem convert (q : Nat) (pos : 0 < q) (le : a ≤ b.first) (x : Bool) :
    attainable buyer n b a rows x ↔
    attainable buyer n (scale q b) (q*a) (rows.map (magnify q)) x := by
  constructor
  · rintro ⟨k,z,m,p,h,e⟩
    have u := refineAt q (scale k b) _ _ _ _ _ pos (Nat.mul_le_mul_left k le) m h
    refine ⟨k,q*z,expand q m,p,?_,?_⟩
    · rw [compose,twice,←Nat.mul_assoc k q,Nat.mul_comm k q]
      rw [compose,twice,←Nat.mul_assoc q k] at u
      exact u
    change _ + _ = 0 ↔ _
    rw [compose,←Nat.mul_assoc k q,Nat.mul_comm k q,←compose,Nat.mul_assoc,lastAt]
    simp only [BookClaimChannelScale.stretch,scale,←Nat.mul_add,Nat.mul_eq_zero,
      Nat.ne_of_gt pos,false_or]
    exact e
  rintro ⟨k,z,m,p,h,e⟩
  rw [compose,←Nat.mul_assoc k q,twice] at h
  refine ⟨k*q,z,m,Nat.mul_pos p pos,h,?_⟩
  rw [←compose,Nat.mul_assoc]
  exact e

theorem iff_trial (d : Data) (x : Bool) :
    attainable d.buyer d.n d.b d.a (d.rs ++ d.us) x ↔ ∃ t : Trial d, t.closed ↔ x = true := by
  constructor
  · rintro ⟨k,z,m,p,h,e⟩
    have eq := d.complete k z m h
    have u : d.run k z m.ys := by unfold Data.run;rw [←eq];exact h
    refine ⟨⟨k,z,m.ys,p,u⟩,?_⟩
    rw [eq] at e
    exact (Nat.add_eq_zero_iff ..).symm.trans e
  rintro ⟨t,e⟩
  exact ⟨t.k,t.z,d.entry t.k t.ys,t.pos,t.success,(Nat.add_eq_zero_iff ..).trans e⟩

def three (b : Amounts) (a : Nat) (xs : List Line) (us : List Row) : Option (Bool × Bool) := do
  let amount := (BookClaimJournal.sums xs).share.first
  let lo := amount - (b.first-a)
  let hi := min a amount
  let mid := min hi (max lo (a-capacity us))
  let l ← check (cut b a lo xs) us
  let m ← check (cut b a mid xs) us
  let h ← check (cut b a hi xs) us
  return (m,l && h)

def calculate (b : Amounts) (a : Nat) (rs us : List Row) :=
  let q := unitFor rs.length b rs
  match BookClaimJournal.run (scale q b) (rs.map (magnify q)) with
  | .error _ => none
  | .ok xs => three (scale q b) (q*a) xs (us.map (magnify q))

theorem exact (rs us : List Row) (le : a ≤ b.first) (v : prior buyer n rs)
    (w : informed buyer n us) (i : known rs) (j : known us) :
    ∃ x y, calculate b a rs us = some (x,y) ∧
      (x = true ↔ attainable buyer n b a (rs ++ us) true) ∧
      (y = false ↔ attainable buyer n b a (rs ++ us) false) := by
  let q := unitFor rs.length b rs
  obtain ⟨pos,xs,p⟩ := (BookClaimScale.complete ..).mp i
  have k : known (us.map (magnify q)) := by
    intro r h
    obtain ⟨s,t,rfl⟩ := List.mem_map.mp h
    exact j s t
  let d : Data := ⟨scale q b,q*a,buyer,n,rs.map (magnify q),us.map (magnify q),xs,
    Nat.mul_le_mul_left q le,priorAt _ _ _ _ v,afterAt _ _ _ _ w,p,k⟩
  have eq (t : Bool) : attainable buyer n b a (rs ++ us) t ↔ ∃ u : Trial d, u.closed ↔ t = true := by
    rw [convert buyer n b a _ q pos le,List.map_append]
    exact iff_trial d t
  obtain ⟨x,y,u,t,f⟩ := sound d
  refine ⟨x,y,?_,?_,?_⟩
  · simp only [calculate,(BookClaimJournal.run_iff ..).mpr p]
    exact u
  · rw [eq]
    simpa using t
  rw [eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have all : ∀ r : Trial d, r.closed := by
      intro r
      apply Classical.byContradiction
      exact fun bad => no ⟨r,iff_of_false bad (by decide)⟩
    exact Bool.false_ne_true (h.symm.trans (f.mpr all))
  rintro ⟨r,g⟩
  cases h : y with
  | false => rfl
  | true => exact False.elim (Bool.false_ne_true (g.mp (f.mp h r)))

end Obligations.Audit.BookClaimRationalNormalize
