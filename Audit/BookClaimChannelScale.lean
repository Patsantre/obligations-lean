import Audit.BookClaimMixedTests
namespace Obligations.Audit.BookClaimChannelScale
open BookClaimChannels BookClaimDivision BookClaimScale
open BookClaimCession (original)
set_option maxHeartbeats 4000000

def stretch (k : Nat) (s : State) : State := ⟨scale k s.held,k*s.acquired⟩

theorem atRow (k : Nat) (s : State) (r : Row) :
    (stretch k s).atRow (magnify k r) = scale k (s.atRow r) := by
  have same : original (magnify k r).money = original r.money := rfl
  cases v : original r.money <;> simp [State.atRow,same,v,stretch,scale]

theorem next (k : Nat) (s : State) (r : Row) (x : Line) :
    (stretch k s).next (magnify k r) (enlarge k x) = stretch k (s.next r x) := by
  have same : original (magnify k r).money = original r.money := rfl
  cases v : original r.money <;>
    simp [State.next,same,v,stretch,scaleAfter,enlarge,scale,after,Nat.mul_sub_left_distrib]

theorem lift (k : Nat) (s : State) (rs : List Row) (xs : List Line) (h : legal s rs xs) :
    legal (stretch k s) (rs.map (magnify k)) (xs.map (enlarge k)) := by
  induction rs generalizing s xs with
  | nil => cases xs <;> first | trivial | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map,legal,atRow,next]
      exact ⟨times _ _ _ _ h.1,ih _ _ h.2⟩

theorem finishAt (k : Nat) (s : State) (rs : List Row) (xs : List Line) :
    finish (stretch k s) (rs.map (magnify k)) (xs.map (enlarge k)) =
      stretch k (finish s rs xs) := by
  induction rs generalizing s xs with
  | nil => cases xs <;> rfl
  | cons r rs ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [List.map,finish,next,ih]

theorem enough (count : Nat) (s : State) (rs : List Row) (len : rs.length = count) (ok : known rs) :
    ∃ k, 0 < k ∧ ∃ xs, legal (stretch k s) (rs.map (magnify k)) xs := by
  induction count generalizing s rs with
  | zero => cases rs <;> first | exact ⟨1,by decide,[],trivial⟩ | contradiction
  | succ count ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      let k := factor (s.atRow r)
      obtain ⟨x,h⟩ := BookClaimScale.next (s.atRow r) r (ok r (List.mem_cons_self ..))
      have u : lawful ((stretch k s).atRow (magnify k r)) (magnify k r) x := by
        rw [atRow]
        exact (BookClaimDivision.exact ..).mp h
      have tail : known (rs.map (magnify k)) := by
        intro t m
        obtain ⟨q,v,rfl⟩ := List.mem_map.mp m
        exact ok q (List.mem_cons_of_mem _ v)
      obtain ⟨l,pos,xs,rest⟩ := ih ((stretch k s).next (magnify k r) x) _ (by simp [Nat.succ.inj len]) tail
      refine ⟨l*k,Nat.mul_pos pos (positive _),enlarge l x::xs,?_⟩
      have pair : stretch (l*k) s = stretch l (stretch k s) := by
        simp [stretch,compose,Nat.mul_assoc]
      rw [pair,←twice]
      simp only [List.map,legal,atRow,next]
      rw [atRow] at u
      exact ⟨times _ _ _ _ u,rest⟩

end Obligations.Audit.BookClaimChannelScale
