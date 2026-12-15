import Audit.BookDocumentSource
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition BookReadings BookChronology Identity
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookBankGap (result lo hi bounds realize distribute endpoints)
variable {Party I : Type} [DecidableEq Party] {r : Profile}
variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)

private def firstSome {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | x :: xs => match f x with
    | some y => some y
    | none => firstSome f xs

private theorem found {α β : Type} (f : α → Option β) (xs : List α) (y : β)
    (e : firstSome f xs = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => cases e
  | cons x xs ih =>
    rw [firstSome] at e
    cases h : f x with
    | some z =>
      rw [h] at e
      exact ⟨x,.head _,h.trans e⟩
    | none =>
      rw [h] at e
      obtain ⟨t,mem,hit⟩ := ih e
      exact ⟨t,.tail _ mem,hit⟩

private theorem miss {α β : Type} (f : α → Option β) (xs : List α)
    (e : firstSome f xs = none) : ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [firstSome] at e
    cases h : f x with
    | some z => rw [h] at e; contradiction
    | none =>
      rw [h] at e
      intro t mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact h
      exact ih e t rest

def onList (ids : List I) (x : I → Choice) :=
  ∀ i ∈ ids, allowed (docs i) (x i) ∧ ∀ j ∈ ids,
    (link i j .penalty = true → (docs i).penalty = (docs j).penalty) ∧
    (link i j .distribution = true → (x i).bankPart = (x j).bankPart) ∧
    (link i j .liability = true → (x i).fee = (x j).fee)

def checkList (ids : List I) (x : I → Choice) :=
  ids.all fun i => decide (x i ∈ options (docs i)) && ids.all fun j =>
    decide ((link i j .penalty = true → (docs i).penalty = (docs j).penalty) ∧
      (link i j .distribution = true → (x i).bankPart = (x j).bankPart) ∧
      (link i j .liability = true → (x i).fee = (x j).fee))

theorem checkList_iff (ids : List I) (x : I → Choice) :
    checkList docs link ids x = true ↔ onList docs link ids x := by
  simp only [checkList,List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff,options_exact,onList]

def search : List I → List I → (I → Choice) → Option (I → Choice)
  | [],_,x => some x
  | i :: todo,done,x =>
    firstSome (fun choice =>
      let y := fun j => if j = i then choice else x j
      if checkList docs link (i :: done) y then search todo (i :: done) y else none) (options (docs i))

def solve (ids : List I) := search docs link ids [] (fun _ => ⟨0,0,0⟩)

theorem sound (todo done : List I) (x z : I → Choice) (ok : onList docs link done x)
    (hit : search docs link todo done x = some z) :
    ∀ all : List I, (∀ i ∈ all, i ∈ todo ∨ i ∈ done) → onList docs link all z := by
  induction todo generalizing done x with
  | nil =>
    cases hit
    intro all cover i hi
    have sub (j) (hj : j ∈ all) := (cover j hj).resolve_left (by simp)
    exact ⟨(ok i (sub i hi)).1,fun j hj => (ok i (sub i hi)).2 j (sub j hj)⟩
  | cons i todo ih =>
    rw [search] at hit
    obtain ⟨c,_,test⟩ := found _ _ _ hit
    dsimp only at test
    split at test
    · next yes =>
      intro all cover
      apply ih _ _ ((checkList_iff ..).mp yes) test all
      intro j hj
      rcases cover j hj with h|h
      · rcases List.mem_cons.mp h with rfl|mem
        · exact .inr (.head _)
        exact .inl mem
      exact .inr (.tail _ h)
    contradiction


theorem complete (z : I → Choice) (ok : consistent docs (fun i j k => link i j k = true) z)
    (todo done : List I) (x : I → Choice) (same : ∀ i ∈ done, x i = z i) :
    search docs link todo done x ≠ none := by
  induction todo generalizing done x with
  | nil => simp [search]
  | cons i todo ih =>
    let y := fun j => if j = i then z i else x j
    have eq (j) (mem : j ∈ i :: done) : y j = z j := by
      by_cases e : j = i
      · subst j; exact if_pos rfl
      exact (if_neg e).trans (same j ((List.mem_cons.mp mem).resolve_left e))
    have valid : checkList docs link (i :: done) y = true := by
      apply (checkList_iff ..).mpr
      intro j hj
      rw [eq j hj]
      refine ⟨ok.1 _,?_⟩
      intro k hk
      rw [eq k hk]
      exact ok.2 j k
    intro bad
    rw [search] at bad
    have fail := miss _ _ bad (z i) ((options_exact ..).mpr (ok.1 i))
    change (if checkList docs link (i :: done) y then search docs link todo (i :: done) y else none) = none at fail
    rw [if_pos valid] at fail
    exact ih _ _ eq fail

theorem solve_exact (ids : List I) (cover : ∀ i, i ∈ ids) :
    solve docs link ids ≠ none ↔ ∃ z, consistent docs (fun i j k => link i j k = true) z := by
  constructor
  · intro test
    cases hit : solve docs link ids with
    | none => exact False.elim (test hit)
    | some z =>
      have valid := sound docs link ids [] (fun _ => ⟨0,0,0⟩) z (by simp [onList]) hit ids (fun _ h => .inl h)
      exact ⟨z,fun i => (valid i (cover i)).1,fun i j => (valid i (cover i)).2 j (cover j)⟩
  rintro ⟨z,ok⟩
  exact complete docs link z ok ids [] _ (by simp)

theorem solve105 (ids : List I) (cover : ∀ i, i ∈ ids)
    (ds : I → Identity.Case String Party r) (tie : I → I → Topic → Prop)
    (des : ∀ i, Describes (ds i) (docs i)) (facts : consistentFacts ds (fun _ => []))
    (linked : ∀ i j k, link i j k = true ↔ linkedTopic ds tie i j k) :
    solve docs link ids ≠ none ↔ JointlyRealizable (together105 ds tie) := by
  rw [solve_exact docs link ids cover,arithmetic105 docs ds tie des facts]
  have eq : (fun i j k => link i j k = true) = linkedTopic ds tie :=
    funext fun i => funext fun j => funext fun k => propext (linked i j k)
  rw [eq]

end Obligations.Audit.BookFill.Documents
