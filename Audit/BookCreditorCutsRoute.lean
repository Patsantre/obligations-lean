import Audit.BookCreditorCutsPair
namespace Obligations.Audit.BookCreditorCuts
open PluralObligation SolidaryCreditors BookPriorityClaim
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n face : Nat}

variable (t : Terms n) (pool : List (Demand n)) (a b : Log n)
variable (p : Bool) (day : Nat) (i : Fin n)

def date (ds : List (Demand n)) := if p then cutoff t day ds else day

def direct (ds : List (Demand n)) :=
  direction t ds (date t p day ds) = .free ∨ direction t ds (date t p day ds) = .one i

def probe (r : Direction n) :=
  if p then test t pool a (⟨day,r⟩ :: b) else test t pool (⟨day,r⟩ :: a) b

theorem probeExact (r : Direction n) :
    probe t pool a b p day r = true ↔ ∃ ds, joint t pool a b ds ∧
      direction t ds (date t p day ds) = r := by
  cases p <;> simp only [probe,Bool.false_eq_true,if_false,if_true,testExact,joint,explains,date,firstRoute]
  all_goals
    apply exists_congr
    intro ds
    simp only [List.forall_mem_cons]
    first
    | exact ⟨by rintro ⟨⟨x,y,z⟩,w⟩; exact ⟨⟨⟨x,z⟩,w⟩,y⟩,
      by rintro ⟨⟨⟨x,z⟩,w⟩,y⟩; exact ⟨⟨x,y,z⟩,w⟩⟩
    | exact ⟨fun ⟨x,y,z⟩ => ⟨⟨x,z⟩,y⟩,fun ⟨⟨x,z⟩,y⟩ => ⟨x,y,z⟩⟩

def possible := probe t pool a b p day .free || probe t pool a b p day (.one i)

theorem possibleExact :
    possible t pool a b p day i = true ↔ ∃ ds, joint t pool a b ds ∧ direct t p day i ds := by
  rw [possible,Bool.or_eq_true,probeExact,probeExact]
  constructor
  · rintro (⟨ds,h,e⟩|⟨ds,h,e⟩)
    · exact ⟨ds,h,.inl e⟩
    exact ⟨ds,h,.inr e⟩
  rintro ⟨ds,h,e|e⟩
  · exact .inl ⟨ds,h,e⟩
  exact .inr ⟨ds,h,e⟩

theorem expansion (ds : List (Demand n)) :
    direct t false day i ds → direct t true day i ds := by
  rintro (h|h)
  · exact .inl ((same_free ..).mpr h)
  exact .inr (keep_one _ _ _ _ h)

theorem gap (ds : List (Demand n)) :
    direct t true day i ds ∧ ¬ direct t false day i ds ↔
    firstRoute t ds day = .one i ∧ direction t ds day = .competing := by
  change (firstRoute t ds day = .free ∨ firstRoute t ds day = .one i) ∧
    ¬(direction t ds day = .free ∨ direction t ds day = .one i) ↔ _
  constructor
  · rintro ⟨e|e,h⟩
    · exact False.elim (h (.inl ((same_free ..).mp e)))
    refine ⟨e,?_⟩
    cases w : direction t ds day with
    | free => exact False.elim (h (.inl w))
    | one j =>
      have eq := Direction.one.inj ((keep_one _ _ _ j w).symm.trans e)
      exact False.elim (h (.inr (eq ▸ w)))
    | competing => rfl
  rintro ⟨e,h⟩
  exact ⟨.inr e,by simp [h]⟩

theorem personal (ds : List (Demand n)) (j : Fin n) (ne : i ≠ j) (later : Nat) :
    active {t with deferredUntil := fun k => if k = j then later else t.deferredUntil k} ds day i ↔
      active t ds day i := by
  unfold active
  apply exists_congr
  intro d
  by_cases e : d.claimant = i <;> simp [effective,e,ne]

end Obligations.Audit.BookCreditorCuts
