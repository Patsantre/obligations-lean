import Audit.BookAuthorArchiveRun
namespace Obligations.Audit.BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion BookChronology Surety
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookEffective

open SuretyConsistency (FilingBounds)
def choose (pick : FilingBounds → Bool) (d : FilingBounds) :=
  if pick d then min d.collectible (d.upper + d.concurrent) else min d.collectible d.lower

def plan (date : Bool) (pick : FilingBounds → Bool) (xs : Journal) (n : Nat) :=
  n = choose pick (key date xs)

theorem all_journals (date : Bool) (delta : Int) (pick : FilingBounds → Bool) :
    primary date delta 0 (plan date pick) ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  unfold primary
  rw [dated_iff]
  refine ⟨And.left,fun h => ⟨h,rfl,?_,?_⟩⟩
  · intro xs n eq
    have both := endpoints endDate (atDay date) (cap date) _
      (summary_ok (record date) endDate (atDay date) xs).2
    change n = choose pick (key date xs) at eq
    rw [eq,choose]
    split
    · exact (BookChronology.range ..).mp both.2
    exact (BookChronology.range ..).mp both.1
  intro xs n ys m h g same
  exact Eq.trans h ((congrArg (choose pick) same).trans (Eq.symm g))

def atCut : Journal := [{BookFill.ChargeTests.later with atTime := endDate}]

theorem gap (date : Bool) (delta : Int) (hb : 0 ≤ delta ∧ delta ≤ 30) :
    primary date delta 0 (plan date (fun _ => false)) ∧
    primary date delta 0 (plan date (fun _ => true)) ∧
    plan date (fun _ => false) atCut 0 ∧ plan date (fun _ => true) atCut (cap date) ∧
    ¬ primary date delta 0 (two atCut 0 atCut (cap date)) := by
  refine ⟨(all_journals ..).mpr hb,(all_journals ..).mpr hb,?_,?_,?_⟩
  · cases date <;> exact Eq.refl _
  · cases date <;> exact Eq.refl _
  intro h
  have same := ((dated_iff .author ..).mp h).2.2.2
    atCut 0 atCut (cap date) (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) rfl
  cases date <;> contradiction

theorem authorPairs (date : Bool) (delta : Int) (hb : 0 ≤ delta ∧ delta ≤ 30)
    (q : Journal → Nat → Prop) :
    primary date delta 0 q ↔ ∀ xs n ys m, q xs n → q ys m →
      primary date delta 0 (two xs n ys m) := by
  have rule := fun z => dated_iff .author date delta 0 z
  constructor
  · intro h xs n ys m hx hy
    obtain ⟨_,_,legalAll,same⟩ := (rule q).mp h
    have sub : ∀ u k, two xs n ys m u k → q u k := by
      rintro u k (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hx
      exact hy
    exact (rule _).mpr ⟨hb,rfl,fun u k a => legalAll u k (sub u k a),
      fun u k v l a b => same u k v l (sub u k a) (sub v l b)⟩
  intro pairs
  refine (rule q).mpr ⟨hb,rfl,?_,?_⟩
  · intro xs n hx
    exact ((rule _).mp (pairs xs n xs n hx hx)).2.2.1 xs n (.inl ⟨rfl,rfl⟩)
  intro xs n ys m hx hy
  exact ((rule _).mp (pairs xs n ys m hx hy)).2.2.2 xs n ys m (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)

end Obligations.Audit.BookAuthorArchive
