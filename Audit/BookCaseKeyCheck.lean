import Audit.BookCaseKeyFull
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)
variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
set_option synthInstance.maxSize 512

def test (u : Ref) (x : Row) (v : Ref) (y : Row) :=
  (if court u x = court v y then match x.award, y.award with
    | some a,some b => decide (a = b)
    | _,_ => true
   else true) &&
  (if bank u x = bank v y then match x.amount,y.amount with
    | some a,some b => decide (a = b)
    | _,_ => true
   else true)

theorem exact_test (u : Ref) (x : Row) (v : Ref) (y : Row) :
    test u x v y = true ↔ agree u x v y := by
  rw [test,Bool.and_eq_true,agree]
  apply and_congr
  · by_cases h : court u x = court v y
    · cases x.award <;> cases y.award <;> simp [sameWhenKnown,h]
    simp [h]
  by_cases h : bank u x = bank v y
  · cases x.amount <;> cases y.amount <;> simp [sameWhenKnown,h]
  simp [h]

def cmp (x y : Ref × Option Row) :=
  match x.2, y.2 with
  | some r, some s => test x.1 r y.1 s
  | _,_ => false

theorem mapped {A D : Type} (f : A → D) (p : D → Bool) (xs : List A) :
    (xs.map f).all p = xs.all (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

def batch (refs : I → Ref) (f : I → Option Row) (ids : List I) :=
  let selected := ids.map (fun i => (refs i, f i))
  selected.all fun x => selected.all (cmp x)

theorem batch_exact (refs : I → Ref) (f : I → Option Row) (ids : List I)
    (cover : ∀ i, i ∈ ids) :
    batch refs f ids = true ↔ ∃ rs, (∀ i, f i = some (rs i)) ∧ consistent refs rs := by
  simp only [batch,mapped,List.all_eq_true,Function.comp_apply]
  constructor
  · intro h
    have each (i) : ∃ r, f i = some r := by
      have yes := h i (cover i) i (cover i)
      cases e : f i with
      | none => rw [e] at yes; exact Bool.noConfusion yes
      | some r => exact ⟨r,rfl⟩
    refine ⟨fun i => (each i).choose,fun i => (each i).choose_spec,?_⟩
    intro i j
    have ok := h i (cover i) j (cover j)
    rw [(each i).choose_spec,(each j).choose_spec] at ok
    exact (exact_test ..).mp ok
  rintro ⟨rs,done,pairs⟩ i _ j _
  rw [done i,done j]
  exact (exact_test ..).mpr (pairs i j)

def inputs : Option I → Option Row
  | none => some (mainRow d)
  | some i => BookPositive.summarize (zs i) (held i)

def withBase (ids : List I) := none :: ids.map some

theorem check_forms (refs : I → Ref) (ids : List I) (cover : ∀ i, i ∈ ids) :
    batch (includeBase refs) (inputs zs held d) (withBase ids) = true ↔ forms zs held d refs := by
  rw [batch_exact _ _ _ (by rintro (_|i) <;> simp [withBase,cover])]
  constructor
  · rintro ⟨rs,read,pairs⟩
    have eq : rs = BookSync.extend (mainRow d) (fun i => rs (some i)) := by
      funext j
      cases j
      · exact (Option.some.inj (read none)).symm
      rfl
    rw [eq] at pairs
    exact ⟨fun i => rs (some i),fun i => read (some i),pairs⟩
  rintro ⟨rs,done,pairs⟩
  exact ⟨BookSync.extend (mainRow d) rs,by rintro (_|i); exact rfl; exact done i,pairs⟩

end Obligations.Audit.BookCaseKey
