import Audit.BookIndemnityChoice
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

variable (a : Accounts) (xs : Book) (key : String) (n : Nat)

theorem feasible_exact : feasible key n (compact xs) (required a xs) = true ↔
    admitted key n (compact xs) ∧ within ((compact xs).map (lock key n)) (required a xs) := by
  simp only [feasible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,admitted]
  apply and_congr_right
  intro _
  constructor
  · intro h p
    by_cases e : ∃ r ∈ compact xs, r.body.pool = p
    · obtain ⟨r,m,rfl⟩ := e
      exact h r m
    have missing := fun r m eq => e ⟨r,m,eq⟩
    have gone (x : Line) (m : x ∈ (compact xs).map (lock key n)) : x.body.pool ≠ p := by
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      unfold lock
      split <;> exact missing r mr
    rw [no_entries _ _ _ gone,no_entries _ _ _ gone,required,no_entries _ _ _ missing]
    simp
  exact fun h r _ => h r.body.pool

def choice := audit a xs && feasible key n (compact xs) (required a xs)

theorem choice_exact (present : ∃ x ∈ xs, x.key = key) :
    choice a xs key n = true ↔ ∃ f, settled a xs f ∧ f key = n := by
  rw [choice,Bool.and_eq_true,audit_exact,feasible_exact]
  have seen (ok : clean a xs) : ∃ x ∈ compact xs, x.key = key := by
    obtain ⟨r,m,e⟩ := present
    obtain ⟨x,h,v⟩ := covers xs ok.1 r m
    exact ⟨x,h,v.1.trans e⟩
  constructor
  · rintro ⟨ok,admitN,roomN⟩
    have found := construct _ _ (apart key n _ (separate _)) (fun r _ => interval r) roomN
    obtain ⟨good,eq⟩ := (pinned _ _ _ _ (seen ok) _).mpr ⟨admitN,found⟩
    exact ⟨_,(correspondence ..).mpr ⟨ok,good⟩,eq⟩
  rintro ⟨f,h,eq⟩
  obtain ⟨ok,w⟩ := (correspondence ..).mp h
  obtain ⟨fit,s⟩ := (pinned _ _ _ _ (seen ok) _).mp ⟨w,eq⟩
  exact ⟨ok,fit,necessary _ _ _ s⟩

def upto : Nat → List Nat
  | 0 => [0]
  | k+1 => (k+1) :: upto k

theorem upto_exact (k : Nat) : n ∈ upto k ↔ n ≤ k := by
  induction k with
  | zero => simp [upto]
  | succ k ih => rw [upto,List.mem_cons,ih]; omega

def values (x : Line) := (upto x.body.eligible).filter (choice a xs x.key)

theorem values_exact (x : Line) (mem : x ∈ xs) :
    n ∈ values a xs x ↔ ∃ f, settled a xs f ∧ f x.key = n := by
  rw [values,List.mem_filter,choice_exact _ _ _ _ ⟨x,mem,rfl⟩,upto_exact]
  apply and_iff_right_of_imp
  rintro ⟨f,h,rfl⟩
  exact (h.2.1 _ mem).1

end Obligations.Audit.BookIndemnity
