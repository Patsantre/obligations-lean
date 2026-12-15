import Audit.BookCellExample
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion
open BookSync (history freeze key file)
open BookPrior (earlier)

def test (past now : Rules) :=
  verify105 (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive (fun _ => sample) past now [()]

theorem scenario_exact (past now : Rules) (n : Nat) :
    (∃ g f u v, scenario past now g f u v ∧ v "цена" "A" "I" = n) ↔
    10 ≤ n ∧ n ≤ 110 ∧ allowed past now n := by
  constructor
  · rintro ⟨g,f,u,v,h,rfl⟩
    have le := (interval105 _).mp ⟨g,f,u,v,h.1,rfl⟩
    exact ⟨le.1,le.2,(reduce _ _ _ _ _ _ h.1).mp h⟩
  rintro ⟨lo',hi',ok⟩
  obtain ⟨g,f,u,v,h,rfl⟩ := (interval105 n).mpr ⟨lo',hi'⟩
  exact ⟨g,f,u,v,(reduce _ _ _ _ _ _ h).mpr ok,rfl⟩

theorem test_exact (past now : Rules) :
    test past now = true ↔ ∃ n, 10 ≤ n ∧ n ≤ 110 ∧ allowed past now n := by
  rw [test,exact105 _ _ _ _ history _ _ _ _ _ _ _ (BookSemantic.nonempty .author) [()] (by intros; simp)]
  constructor
  · rintro ⟨g,f,u,v,h⟩
    exact ⟨_,(scenario_exact past now _).mp ⟨g,f,u,v,h,rfl⟩⟩
  rintro ⟨n,e⟩
  obtain ⟨g,f,u,v,h,_⟩ := (scenario_exact past now n).mpr e
  exact ⟨g,f,u,v,h⟩

def free : Rules := fun _ _ _ _ => true

def minimum (x y : Nat) : Rules := fun _ k j n =>
  if j = "I" then decide ((if k = "A" then x else y) ≤ n) else true

theorem threshold (x y : Nat) :
    test free (minimum x y) = true ↔ x ≤ 110 ∧ y ≤ 100 ∧ x + y ≤ 110 := by
  rw [test_exact]
  simp [allowed,free,minimum,show "B" ≠ "A" by decide,show "II" ≠ "I" by decide]
  constructor
  · rintro ⟨n,h⟩; omega
  intro h
  exact ⟨max 10 x,by omega⟩

theorem conflict :
    test free (minimum 60 0) = true ∧ test free (minimum 0 60) = true ∧
    test free (minimum 60 60) ≠ true ∧ test free (minimum 60 50) = true := by
  simp only [ne_eq,threshold]
  omega

theorem forced_pair (n : Nat) :
    (∃ g f u v, scenario free (minimum 60 50) g f u v ∧ v "цена" "A" "I" = n) ↔
    n = 60 := by
  rw [scenario_exact]
  simp [allowed,free,minimum,show "B" ≠ "A" by decide,show "II" ≠ "I" by decide]
  omega

end Obligations.Audit.BookCell
