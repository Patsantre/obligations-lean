import Audit.BookCreditorCutsTime
namespace Obligations.Audit.BookCreditorCuts
open PluralObligation SolidaryCreditors BookPriorityClaim
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n face : Nat}

abbrev Log (n : Nat) := List (Observation n)
def lastDay : Log n → Nat
  | [] => 0
  | o :: os => max o.day (lastDay os)

theorem bound (o : Observation n) (os : Log n) (m : o ∈ os) : o.day ≤ lastDay os := by
  induction os with
  | nil => contradiction
  | cons a os ih =>
    rw [lastDay]
    rcases List.mem_cons.mp m with rfl|e
    · omega
    have := ih e
    omega

variable (t : Terms n) (pool : List (Demand n)) (main first : Log n)

def joint (ds : List (Demand n)) :=
  explains t pool main ds ∧ ∀ o ∈ first, firstRoute t ds o.day = o.route

def rows (k : Nat) : Log n :=
  main ++ lower n k ++ first.map fun o => ⟨min o.day k,o.route⟩

theorem translate (ds : List (Demand n)) (k : Nat) (e : cutoff t (lastDay first) ds = k) :
    joint t pool main first ds ↔ explains t pool (rows main first k) ds := by
  have eq (o : Observation n) (m : o ∈ first) :
      firstRoute t ds o.day = direction t ds (min o.day k) := by
    rw [firstRoute,truncate _ _ _ _ (bound o first m),e]
  have lo := (lowerExact t ds (lastDay first) k (e ▸ limit t ds (lastDay first))).mpr (Nat.le_of_eq e.symm)
  constructor
  · rintro ⟨⟨sub,a⟩,b⟩
    refine ⟨sub,fun o m => ?_⟩
    rcases (ChoiceLossBook.mem_append ..).mp m with u|u
    · exact ((ChoiceLossBook.mem_append ..).mp u).elim (a o) (lo o)
    obtain ⟨p,r,rfl⟩ := List.mem_map.mp u
    exact (eq p r).symm.trans (b p r)
  rintro ⟨sub,h⟩
  refine ⟨⟨sub,fun o m => h _ (by simp [rows,m,ChoiceLossBook.mem_append])⟩,fun o m => ?_⟩
  rw [eq o m]
  exact h ⟨min o.day k,o.route⟩ ((ChoiceLossBook.mem_append ..).mpr (.inr (List.mem_map.mpr ⟨o,m,rfl⟩)))

def testAt (k : Nat) :=
  feasible t pool (rows main first k) &&
    decide (cutoff t (lastDay first) (maximal t pool (rows main first k)) = k)

theorem atExact (k : Nat) :
    testAt t pool main first k = true ↔
    ∃ ds, joint t pool main first ds ∧ cutoff t (lastDay first) ds = k := by
  rw [testAt,Bool.and_eq_true,feasible_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨yes,e⟩
    exact ⟨_,(translate _ _ _ _ _ _ e).mpr
      ⟨fun _ m => (List.mem_filter.mp m).1,(common_history ..).mp yes⟩,e⟩
  rintro ⟨ds,u,e⟩
  have h := (translate _ _ _ _ _ _ e).mp u
  have le : k ≤ lastDay first := e ▸ limit t ds (lastDay first)
  have all := (common_history t pool (rows main first k)).mp ⟨ds,h⟩
  refine ⟨⟨ds,h⟩,Nat.le_antisymm ?_ ((lowerExact _ _ _ _ le).mp
    (fun o m => all o (by simp [rows,m,ChoiceLossBook.mem_append])))⟩
  apply (before _ _ _ _ le).mpr
  rcases (before t ds _ _ le).mp (Nat.le_of_eq e) with eq|⟨i,d,m,a,c⟩
  · exact .inl eq
  exact .inr ⟨i,d,included _ _ _ h d m,a,c⟩

def test := (candidates pool (lastDay first)).any (testAt t pool main first)

theorem testExact : test t pool main first = true ↔ ∃ ds, joint t pool main first ds := by
  rw [test,List.any_eq_true]
  constructor
  · rintro ⟨k,_,h⟩
    obtain ⟨ds,a,_⟩ := (atExact ..).mp h
    exact ⟨ds,a⟩
  rintro ⟨ds,h⟩
  exact ⟨_,candidate t ds _ pool h.1.1,(atExact ..).mpr ⟨ds,h,rfl⟩⟩

end Obligations.Audit.BookCreditorCuts
