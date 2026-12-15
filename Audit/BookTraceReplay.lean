import Audit.BookTraceIntegrity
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
variable (xs : Lawsuits Id Party) (n : Nat)

theorem replace_sheet (o : Full d.V) (h : common R F ((A) xs) o)
    (validN : Witness SuretyConsistency.filingModel (docket d.out d.cut d.day d.amount xs) n) :
    common R F ((A) xs) (setSurviving o (n)) ∧
    ∀ k, read (setSurviving o (n)) k = some (atBalance d.p d.a d.b d.other n k) := by
  have accept := (BookColumns.joint R W (stamp d.cut d.day xs) r _).mp h
  obtain ⟨core,extra⟩ := (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D xs r o).mp accept
  obtain ⟨matched,_,_,eq⟩ := (exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mp core
  have fit := (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms xs r d.rows o).mp extra
  have recEq : read (setSurviving o (n)) = record d.p d.a d.b d.other (n) := by
    funext k
    cases k <;> first | rfl | exact congrFun eq _
  constructor
  · apply (BookColumns.joint R W (stamp d.cut d.day xs) r _).mpr
    apply (whole_exact d.p d.out d.a d.b d.other d.cut d.day d.amount D xs r _).mpr
    exact ⟨(exact_result _ _ _ _ _ _ _ _ _ _ d.ord _).mpr
      ⟨matched,_,validN,recEq⟩,
      (fits_iff d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms xs r d.rows _).mpr
        (static_move d.fixed d.terms xs xs r o _ fit)⟩
  intro k
  rw [recEq]
  cases k <;> rfl

theorem replace_value (validN : Witness SuretyConsistency.filingModel (docket d.out d.cut d.day d.amount xs) n) (y : (planOf d).Result) (base : runAt d xs y) :
    ∃ z, runAt d xs z ∧ (∀ k, (planOf d).ledger z k = some (atBalance d.p d.a d.b d.other n k)) ∧
      ∀ q, q ≠ paragraph .suit → reply d z q = reply d y q := by
  let _ : DecidableEq (Slot R) := Classical.typeDecidableEq _
  obtain ⟨pick,eq,valid⟩ := assignments R F (domain (histories d.cut d.day) r) ((A) xs) y base.1
  obtain ⟨nextSheet,ledger⟩ := replace_sheet d xs n y.1 (RegistryIdentity.extract R F _ _ y base.1) validN
  let nextPick := fun (k : Slot R) =>
    if h : U = k then some (h ▸ (show Answer R F U from n) : Answer R F k) else pick k
  let o := setSurviving y.1 (n)
  have ok (k) (usedK : used R F ((A) xs) k) :
      ∃ v, nextPick k = some v ∧ explains R F ((A) xs) o k v := by
    simp only [nextPick]
    split
    · next h =>
        subst k
        obtain ⟨v,hv⟩ := nextSheet U usedK
        have e := suit_value d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows xs _ v hv
        have same : (show Answer R F U from n) = v := Option.some.inj e
        rw [← same] at hv
        exact ⟨_,rfl,hv⟩
    · next h =>
        obtain ⟨v,hit,hv⟩ := valid k (every_slot d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows xs k)
        exact ⟨v,hit,move_explanation d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows
          d.fixed y.1 _ xs xs k (Ne.symm h) v hv⟩
  let z : (planOf d).Result := (o,fun i => nextPick (index R i))
  have w : Witness M ((A) xs) z := by
    have result := RegistryIdentity.assemble R F (domain (histories d.cut d.day) r) ((A) xs) o nextPick ok
    have on (i) : (F).active i ((A) xs) = true := by
      obtain ⟨j,⟨⟩⟩ := i
      exact active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows j (stamp d.cut d.day xs)
    simp only [on,if_true] at result
    exact result
  have kept (q) (h : q ≠ paragraph .suit) : reply d z q = reply d y q := by
    have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day xs)
    have hit : z.2 (q,()) = y.2 (q,()) :=
      (dif_neg (Ne.symm (off_suit d q h))).trans (eq (q,()) on).symm
    exact congrArg (fun x => (⟨_,(F).args (index R (q,())),x⟩ : Reply)) hit
  refine ⟨z,⟨w,?_⟩,ledger,kept⟩
  intro q fixed
  have h : q ≠ paragraph .suit := by
    rintro rfl
    change false = true at fixed
    contradiction
  rw [kept q h]
  exact base.2 q fixed

end Obligations.Audit.BookFill.Identity
