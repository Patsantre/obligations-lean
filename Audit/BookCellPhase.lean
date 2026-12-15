import Audit.BookCellMerge
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion

abbrev Caps := String → Amounts
variable (ls : Schedule) (a : Rules) (acc : Accounts) (c : Caps) (xs scope : Book)

def phase (f : Allocation) (v : Tables) :=
  settled acc xs f ∧ ∀ p, live scope p →
    fits p f (c p) (ls p).keys (compact xs) (v p) ∧
    guarded p (a p) (ls p).keys (compact xs) (v p)

def run :=
  scope.all fun r =>
    let p := r.body.pool
    solve p (a p) (ls p).keys (compact xs) (c p) (required acc xs p)

theorem phase_exact (ok : clean acc xs) (incl : ∀ r ∈ xs, r ∈ scope)
    (hd : ∀ p, live scope p → distinct (ls p).keys) :
    run ls a acc c xs scope = true ↔ ∃ f v, phase ls a acc c xs scope f v := by
  rw [run,List.all_eq_true]
  constructor
  · intro all
    have possibleAt (p : String) : ∃ m, live scope p →
        plan p (a p) (ls p).keys (compact xs) (c p) (required acc xs p) m := by
      by_cases l : live scope p
      · obtain ⟨r,h,e⟩ := l
        subst p
        obtain ⟨m,good⟩ := (solve_exact _ _ _ (compact xs) (separate _) (hd _ ⟨r,h,rfl⟩) _ _).mp (all r h)
        exact ⟨m,fun _ => good⟩
      exact ⟨fun _ _ => 0,fun h => False.elim (l h)⟩
    let v := fun p => Classical.choose (possibleAt p)
    have good (p) (h : live scope p) := Classical.choose_spec (possibleAt p) h
    have valid (p) (h : live scope p) :=
      local_ok ls v (compact xs) p (a p) (c p) (required acc xs p) (separate _) (good p h)
    refine ⟨merge ls v (compact xs),v,(correspondence ..).mpr ⟨ok,?_,?_⟩,fun p l =>
      ⟨(valid p l).1,(valid p l).2.1⟩⟩
    · intro r m
      have l : live scope r.body.pool := ⟨r,incl r (source _ _ m),rfl⟩
      have b := (good _ l).1 r m
      rw [lookup _ _ (compact xs) (separate _) r m]
      exact ⟨by simpa [lo,v] using b.1,by simpa [hi,v] using b.2.1⟩
    intro p
    by_cases l : live scope p
    · exact (valid p l).2.2
    have gone : ∀ x ∈ compact xs, x.body.pool ≠ p :=
      fun x m e => l ⟨x,incl x (source _ _ m),e⟩
    simp [required,no_entries _ p _ gone]
  rintro ⟨f,v,h,each⟩ r m
  have l : live scope r.body.pool := ⟨r,m,rfl⟩
  have b := ((correspondence ..).mp h).2
  exact (solve_exact _ _ _ (compact xs) (separate _) (hd _ l) _ _).mpr
    ⟨v _,local_back ls v _ _ _ _ _ f (each _ l).1 (each _ l).2 b.1 (b.2 _)⟩

end Obligations.Audit.BookCell
