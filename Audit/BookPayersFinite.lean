import Audit.BookPayersSchedule
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


open DatedObservations

def inspect (i : K) (rs : List (Slice K)) :=
  review ls cs && decide (rs.map Prod.fst = free cs) &&
    (rs.all fun r => decide (r.2 ≤ r.1.amount)) &&
    (origin :: dates ls cs).all fun u =>
      decide (seen rs u ≤ cap ls cs u i ∧
        amount (free cs) u ≤ seen rs u + (pool ls cs u - cap ls cs u i))

theorem seen_same (rs : List (Slice K)) (a b : Moment)
    (h : ∀ x ∈ (rs.map Prod.fst).map Reimbursement.atTime, a.before x = b.before x) :
    seen rs a = seen rs b := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun x m => h x (.tail _ m))
    have head := h r.1.atTime (.head _)
    simp only [seen,List.foldr,head] at tail ⊢
    rw [tail]

theorem remaining (i : K) (m : i ∈ ids ls cs) (a b : Moment) (past : b.before a = false) :
    pool ls cs a - cap ls cs a i ≤ pool ls cs b - cap ls cs b i := by
  have d : distinct (ids ls cs) := nodup _
  have l := apart _ i d m (cap ls cs a)
  have r := apart _ i d m (cap ls cs b)
  have o := sum_le (ids ls cs) _ _ (fun k _ => monotoneOff ls cs i a b past k)
  change sum (off i (cap ls cs a)) (ids ls cs) ≤ sum (off i (cap ls cs b)) (ids ls cs) at o
  unfold pool
  omega

theorem inspect_iff (i : K) (m : i ∈ ids ls cs) (rs : List (Slice K)) :
    inspect ls cs i rs = true ↔ completes ls cs i rs := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨ok,rows⟩,fit⟩,each⟩
    have law := sound _ _ ok
    apply sufficient _ _ _ m
    refine ⟨rows,fit,fun u k => Nat.le_trans (Nat.le_add_right ..) (law.2 u k),?_⟩
    intro u
    obtain ⟨v,mv,past,same⟩ := representative (dates ls cs) u
    have seenAt := seen_same rs v u (by
      rw [rows]
      exact fun x mx => same x (List.mem_append_of_mem_right _ mx))
    rw [←seenAt,←(stable ls cs v u same).2.2]
    obtain ⟨l,r⟩ := each v mv
    exact ⟨Nat.le_trans l (mono ls cs _ _ past _),
      Nat.le_trans r (Nat.add_le_add_left (remaining ls cs i m _ _ past) _)⟩
  intro h
  obtain ⟨rows,fit,_,each⟩ := necessary ls cs i m rs h
  obtain ⟨ps,ok,_⟩ := h
  exact ⟨⟨⟨complete ls cs ps ok,rows⟩,fit⟩,fun u _ => each u⟩

end Obligations.Audit.BookPayers
