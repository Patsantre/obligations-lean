import Audit.BookVersionsIntersection
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin
open BookBankGap (result lo hi)
variable (src : I → Source P r)
local notation "Docs" => inputs src
local notation "Books" => books src
local notation "Ties" => ties src
local notation "Linked" => linkedTopic (books src) (ties src)


def pairOf (i j : I) (b : Bool) := if b then src j else src i

theorem pairwise_exact : JointlyRealizable (combined src) ↔
    ∀ i j, JointlyRealizable (combined (pairOf src i j)) := by
  simp only [simultaneous_revisions]
  constructor
  · rintro ⟨c,b⟩ i j
    constructor
    · intro x y
      cases x <;> cases y
      · exact c i i
      · exact c i j
      · exact c j i
      · exact c j j
    intro x y
    cases x <;> cases y
    · exact b i i
    · exact b i j
    · exact b j i
    · exact b j j
  intro h
  exact ⟨fun i j => (h i j).1 false true,fun i j => (h i j).2 false true⟩

theorem obstruction : ¬ JointlyRealizable (combined src) ↔
    ∃ i j, i ≠ j ∧ ¬ JointlyRealizable (combined (pairOf src i j)) := by
  rw [pairwise_exact]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    obtain ⟨j,hj⟩ := Classical.not_forall.mp hi
    refine ⟨i,j,?_,hj⟩
    rintro rfl
    apply hj
    rw [simultaneous_revisions]
    constructor
    · intro x y _
      simp [pairOf]
    intro x y n m _ a b
    simp [pairOf] at a b ⊢
    rw [Option.some.inj (a.symm.trans b)]
  rintro ⟨i,j,_,bad⟩ ok
  exact bad (ok i j)

theorem universe105 (reg : Register P) (h : ∀ i, reflects (src i) reg) :
    JointlyRealizable (combined src) :=
  by
    rw [simultaneous_revisions,← sources105,register_exact]
    exact ⟨reg,h⟩

theorem single_register (s : Source P r) : ∃ reg, reflects s reg := by
  let singleton : Unit → Source P r := fun _ => s
  have good : JointlyRealizable (combined singleton) := by
    rw [simultaneous_revisions]
    constructor
    · exact fun _ _ _ => rfl
    intro i j n m _ a b
    change s.difference = some n at a
    change s.difference = some m at b
    rw [Option.some.inj (a.symm.trans b)]
  obtain ⟨reg,h,_⟩ := (all_replies singleton).mp good
  exact ⟨reg,h ()⟩

theorem unrestricted (h : ∃ reg : Register P, ∀ s : Source P r, reflects s reg) :
    JointlyRealizable (combined src) := by
  obtain ⟨reg,f⟩ := h
  exact universe105 src reg (fun i => f (src i))

theorem no_unrestricted_register :
    ¬ ∃ reg : Register String, ∀ s : Source String sarbash, reflects s reg := by
  rintro ⟨reg,h⟩
  let n : Tests.Pending := ⟨15,by decide⟩
  let a : ChargeTests.Observed := ⟨17,by decide⟩
  have bad := (Tests.mixed n a a).mp (unrestricted (Tests.records n a a) ⟨reg,h⟩)
  exact (by decide : (15 : Nat) ≠ 16) bad.1
end Obligations.Audit.BookFill.Versions
