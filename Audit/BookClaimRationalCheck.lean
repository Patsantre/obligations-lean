import Audit.BookClaimRationalDecision
namespace Obligations.Audit.BookClaimRationalCheck
open BookClaimRational BookClaimRationalOrder BookClaimRationalDecision
open BookClaimChannels BookClaimDivision BookClaimScale BookClaimMixedScale
open BookClaimChannelScale (stretch)
set_option maxHeartbeats 5000000

def unit : Nat → State → List Row → Nat
  | 0,_,_ => 1
  | _+1,_,[] => 1
  | count+1,s,r::rs =>
    let k := factor (s.atRow r)
    match step (scale k (s.atRow r)) (magnify k r) with
    | .error _ => 1
    | .ok x => unit count ((stretch k s).next (magnify k r) x) (rs.map (magnify k)) * k

theorem enough (count : Nat) (s : State) (rs : List Row) (len : rs.length = count) (ok : known rs) :
    let k := unit count s rs
    0 < k ∧ ∃ xs, legal (stretch k s) (rs.map (magnify k)) xs := by
  induction count generalizing s rs with
  | zero => cases rs <;> first | exact ⟨Nat.zero_lt_succ 0,[],trivial⟩ | contradiction
  | succ count ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      let k := factor (s.atRow r)
      obtain ⟨x,h⟩ := BookClaimScale.next (s.atRow r) r (ok r (List.mem_cons_self ..))
      have u : lawful ((stretch k s).atRow (magnify k r)) (magnify k r) x := by
        rw [BookClaimChannelScale.atRow]
        exact (BookClaimDivision.exact ..).mp h
      have tail : known (rs.map (magnify k)) := by
        intro t m
        obtain ⟨q,v,rfl⟩ := List.mem_map.mp m
        exact ok q (List.mem_cons_of_mem _ v)
      obtain ⟨pos,xs,rest⟩ := ih ((stretch k s).next (magnify k r) x) _ (by simp [Nat.succ.inj len]) tail
      let l := unit count ((stretch k s).next (magnify k r) x) (rs.map (magnify k))
      simp only [unit,h]
      refine ⟨Nat.mul_pos pos (positive _),enlarge l x::xs,?_⟩
      have pair : stretch (l*k) s = stretch l (stretch k s) := by
        simp [stretch,compose,Nat.mul_assoc]
      rw [pair,←twice]
      simp only [List.map,legal,BookClaimChannelScale.atRow,BookClaimChannelScale.next]
      rw [BookClaimChannelScale.atRow] at u
      exact ⟨times _ _ _ _ u,rest⟩

def check (s : State) (rs : List Row) : Option Bool :=
  let k := unit rs.length s rs
  let scaled := stretch k s
  let rows := rs.map (magnify k)
  match run scaled rows with
  | .error _ => none
  | .ok xs =>
    let t := finish scaled rows xs
    some (decide (t.held.first = 0 ∧ t.acquired = 0))

def probe (d : Data) (z : Nat) := check (BookClaimMixed.cut d.b d.a z d.xs) d.us

theorem computed (d : Data) (z : Nat) (lo : d.low ≤ z) (hi : z ≤ d.high) :
    ∃ t : Trial d, t.fixed z ∧ ∃ b, probe d z = some b ∧ (b = true ↔ t.closed) := by
  let s := BookClaimMixed.cut d.b d.a z d.xs
  let k := unit d.us.length s d.us
  obtain ⟨p,xs,h⟩ := enough _ s _ rfl d.orders
  have eq : d.start k (k*z) = stretch k s := cutAt ..
  have ok : d.run k (k*z) xs := (d.run_iff ..).mpr
    ⟨⟨Nat.mul_le_mul_left k lo,Nat.mul_le_mul_left k hi⟩,by rw [eq];exact h⟩
  refine ⟨⟨k,k*z,xs,p,ok⟩,rfl,decide ((finish (stretch k s) (d.us.map (magnify k)) xs).held.first = 0 ∧
    (finish (stretch k s) (d.us.map (magnify k)) xs).acquired = 0),?_,?_⟩
  · change check s d.us = _
    simp only [check,(correct ..).mpr h]
  · simp only [Trial.closed,Trial.last,Data.outcome,eq,decide_eq_true_eq]

def decideDebt (d : Data) : Option (Bool × Bool) := do
  let l ← probe d d.low
  let m ← probe d (test d)
  let h ← probe d d.high
  return (m,l && h)

theorem sound (d : Data) :
    ∃ a b, decideDebt d = some (a,b) ∧ (a = true ↔ ∃ t : Trial d, t.closed) ∧
      (b = true ↔ ∀ t : Trial d, t.closed) := by
  have le := d.ordered
  obtain ⟨l,i,x,e,c⟩ := computed d d.low (Nat.le_refl _) le
  obtain ⟨m,j,y,f,u⟩ := computed d (test d) (by unfold test;omega) (by unfold test;omega)
  obtain ⟨h,q,z,g,v⟩ := computed d d.high le (Nat.le_refl _)
  exact ⟨y,x && z,by simp [decideDebt,e,f,g],u.trans (BookClaimRationalDecision.any m j).symm,
    by rw [Bool.and_eq_true,c,v,every l h i q]⟩

end Obligations.Audit.BookClaimRationalCheck
