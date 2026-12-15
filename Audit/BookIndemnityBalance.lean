import Audit.BookIndemnitySplit
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

variable (a : Accounts) (xs : Book)
def required (p : String) := min (room (a p)) (total p gross (compact xs))

def settled (f : Allocation) :=
  clean a xs ∧ (∀ r ∈ xs, respects r f) ∧
  ∀ p, let n := total p (atKey f) (compact xs)
       n ≤ room (a p) ∧ (n = room (a p) ∨ n = total p gross (compact xs))

theorem valid_compact (h : clean a xs) (r : Line) (m : r ∈ compact xs) :
    low r ≤ gross r ∧ gross r ≤ cash r := by
  have ok := h.2.1 r (source _ _ m)
  exact ⟨ok.2.2.2.2,ok.2.2.2.1⟩

theorem interval (r : Line) :
    low r ≤ high r := by
  cases e : r.value <;> simp [low,high,e]

theorem correspondence (f : Allocation) :
    settled a xs f ↔ clean a xs ∧ possible (compact xs) (required a xs) f := by
  constructor
  · rintro ⟨ok,all,cap⟩
    have each := (preserves_rows _ ok.1 f).mpr all
    refine ⟨ok,fun r m => (bounds _ f (valid_compact _ _ ok r m).1).mp (each r m),?_⟩
    intro p
    have le := monotone p (atKey f) gross (compact xs) (fun r m => (each r m).1)
    have cond := cap p
    unfold required
    dsimp only at cond
    omega
  rintro ⟨ok,ranges,hit⟩
  refine ⟨ok,(preserves_rows _ ok.1 f).mp (fun r m =>
    (bounds _ _ (valid_compact _ _ ok r m).1).mpr (ranges r m)),?_⟩
  intro p
  dsimp only
  rw [hit p,required]
  omega

def allocate := assign (compact xs) (required a xs)

theorem exact (h : clean a xs) :
    (∃ f, settled a xs f) ↔ within (compact xs) (required a xs) := by
  constructor
  · rintro ⟨f,p⟩
    exact necessary _ _ f ((correspondence ..).mp p).2
  intro w
  exact ⟨allocate a xs,(correspondence ..).mpr
    ⟨h,construct _ _ (separate _) (fun r _ => interval r) w⟩⟩

theorem no_entries (p : String) (f : Line → Nat) (absent : ∀ x ∈ xs, x.body.pool ≠ p) :
    total p f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [total,if_neg (absent _ (.head _)),ih (fun x m => absent x (.tail _ m)),Nat.zero_add]

def check :=
  audit a xs && (compact xs).all fun x =>
    decide (total x.body.pool low (compact xs) ≤ required a xs x.body.pool ∧
      required a xs x.body.pool ≤ total x.body.pool high (compact xs))

theorem checked : check a xs = true ↔ clean a xs ∧ within (compact xs) (required a xs) := by
  simp only [check,Bool.and_eq_true,audit_exact,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    intro p
    by_cases e : ∃ x ∈ compact xs, x.body.pool = p
    · obtain ⟨x,m,rfl⟩ := e
      exact h x m
    have zero (f) := no_entries (compact xs) p f (fun x m eq => e ⟨x,m,eq⟩)
    simp [required,zero]
  rintro ⟨ok,h⟩
  exact ⟨ok,fun x _ => h x.body.pool⟩

theorem check_exact : check a xs = true ↔ ∃ f, settled a xs f := by
  rw [checked]
  exact ⟨fun h => (exact _ _ h.1).mpr h.2,fun ⟨f,s⟩ => ⟨s.1,(exact _ _ s.1).mp ⟨f,s⟩⟩⟩

theorem computed (h : check a xs = true) : settled a xs (allocate a xs) :=
  let ok := (checked ..).mp h
  (correspondence ..).mpr ⟨ok.1,construct _ _ (separate _) (fun r _ => interval r) ok.2⟩

end Obligations.Audit.BookIndemnity
