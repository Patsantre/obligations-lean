import Audit.BookOriginFiled
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

variable (start xs : Lawsuits Id Party) (pickN : Key → Nat)

theorem reprice (fitN : ∀ k, (planOf d).low xs k ≤ pickN k ∧ pickN k ≤ (planOf d).high xs k) (o : Full d.V) (h : common R F ((A) start) o)
    :
    common R F ((A) xs) (setSurviving o (pickN .surviving)) ∧
    ∀ k, read (setSurviving o (pickN .surviving)) k = some (pickN k) := by
  have accept := (BookColumns.joint R W (stamp d.cut d.day start) r _).mp h
  obtain ⟨core,extra⟩ := (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D start r o).mp accept
  obtain ⟨matched,_,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mp core
  have fit := (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms start r d.rows o).mp extra
  have recEq : read (setSurviving o (pickN .surviving)) = record d.p d.a d.b d.other (pickN .surviving) := by
    funext k
    cases k <;> first | rfl | exact congrFun eq _
  constructor
  · apply (BookColumns.joint R W (stamp d.cut d.day xs) r _).mpr
    apply (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D xs r _).mpr
    exact ⟨(exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mpr
      ⟨matched,_,(range d.cut d.day d.amount _ _).mpr (fitN .surviving),recEq⟩,
      (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms xs r d.rows _).mpr
        (static_move d.fixed d.terms start xs r o _ fit)⟩
  intro k
  rw [recEq]
  have le := fitN k
  cases k <;> first | rfl | exact congrArg some (Nat.le_antisymm le.1 le.2)

theorem transfer (fitN : ∀ k, (planOf d).low xs k ≤ pickN k ∧ pickN k ≤ (planOf d).high xs k) (y : (planOf d).Result) (base : runAt d start y) :
    ∃ z, runAt d xs z ∧ (∀ k, (planOf d).ledger z k = some (pickN k)) ∧
      ∀ q, q ≠ paragraph .suit → reply d z q = reply d y q := by
  let _ : DecidableEq (Slot R) := Classical.typeDecidableEq _
  obtain ⟨pick,eq,valid⟩ := assignments R F (domain (histories d.cut d.day) r) ((A) start) y base.1
  obtain ⟨nextSheet,ledger⟩ := reprice d start xs pickN fitN y.1 (RegistryIdentity.extract R F _ _ y base.1)
  let nextPick := fun (k : Slot R) =>
    if h : U = k then some (h ▸ (show Answer R F U from pickN .surviving) : Answer R F k) else pick k
  let o := setSurviving y.1 (pickN .surviving)
  have ok (k) (usedK : used R F ((A) xs) k) :
      ∃ v, nextPick k = some v ∧ explains R F ((A) xs) o k v := by
    simp only [nextPick]
    split
    · next h =>
        subst k
        obtain ⟨v,hv⟩ := nextSheet U usedK
        have e := suit_value d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows xs _ v hv
        have same : (show Answer R F U from pickN .surviving) = v := Option.some.inj e
        rw [← same] at hv
        exact ⟨_,rfl,hv⟩
    · next h =>
        obtain ⟨v,hit,hv⟩ := valid k (every_slot d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows start k)
        exact ⟨v,hit,move_explanation d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows
          d.fixed y.1 _ start xs k (Ne.symm h) v hv⟩
  let z : (planOf d).Result := (o,fun i => nextPick (index R i))
  have w : Witness M ((A) xs) z := by
    have result := RegistryIdentity.assemble R F (domain (histories d.cut d.day) r) ((A) xs) o nextPick ok
    have on (i) : (F).active i ((A) xs) = true := by
      obtain ⟨j,⟨⟩⟩ := i
      exact active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows j (stamp d.cut d.day xs)
    simp only [on,if_true] at result
    exact result
  have kept (q) (h : q ≠ paragraph .suit) : reply d z q = reply d y q := by
    have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day start)
    have hit : z.2 (q,()) = y.2 (q,()) :=
      (dif_neg (Ne.symm (off_suit d q h))).trans (eq (q,()) on).symm
    exact congrArg (fun x => (⟨_,(F).args (index R (q,())),x⟩ : Reply)) hit
  refine ⟨z,⟨w,?_⟩,ledger,kept⟩
  intro q fixed
  have h : q ≠ paragraph .suit := by
    rintro rfl
    change false = true at fixed
    contradiction
  rw [kept q h,query_stable d xs q h,← query_stable d start q h]
  exact base.2 q fixed

end Obligations.Audit.BookFill.Identity

