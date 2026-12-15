import Audit.BookPayersMixed
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


abbrev Slice (K : Type) := Row K × Nat

def extract (i : K) (ps : List (Posting K)) : List (Slice K) :=
  ps.map fun a => (a.row,a.share i)

def remainder (r : Slice K) : Row K :=
  {r.1 with amount := r.1.amount - r.2}

def seen (rs : List (Slice K)) (u : Moment) :=
  rs.foldr (fun r n => if u.before r.1.atTime then n else r.2 + n) 0

def small (rs : List (Slice K)) := ∀ r ∈ rs, r.2 ≤ r.1.amount

theorem totalSeen (rs : List (Slice K)) (u : Moment) (h : small rs) :
    seen rs u + amount (rs.map remainder) u = amount (rs.map Prod.fst) u := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun a m => h a (.tail _ m))
    have b := h r (.head _)
    cases e : u.before r.1.atTime <;>
      simp [seen,amount,remainder,e] at tail ⊢ <;> omega

theorem reading (i : K) (ps : List (Posting K)) (u : Moment) :
    seen (extract i ps) u = used ps u i := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp [seen,extract,used] at ih ⊢;rw [ih]

theorem rowMap (i : K) (ps : List (Posting K)) :
    (extract i ps).map Prod.fst = ps.map Posting.row := by
  induction ps with
  | nil => rfl
  | cons a ps ih => simp [extract] at ih ⊢;exact ih

theorem monotoneOff (i : K) : Monotone (fun u => off i (cap ls cs u)) := by
  intro a b past k
  by_cases e : k = i
  · simp [off,e]
  simpa [off,e] using mono ls cs a b past k

theorem sorted (rs : List (Slice K)) (h : Ordered (rs.map Prod.fst)) :
    Ordered (rs.map remainder) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    rw [List.map_cons,Ordered] at h ⊢
    refine ⟨?_,ih h.2⟩
    intro s m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact h.1 a.1 (List.mem_map_of_mem _ ma)

end Obligations.Audit.BookPayers
