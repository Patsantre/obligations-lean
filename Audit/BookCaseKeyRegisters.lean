import Audit.BookCaseKeySources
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

variable (refs : I → Ref) (rs : I → Row)

theorem unique_register (u v : Register) (hu : exactRegister refs rs u) (hv : exactRegister refs rs v) :
    u = v := by
  have ext {A D : Type} (f g : A → Option D)
      (h : ∀ x y, f x = some y ↔ g x = some y) : f = g := by
    funext x
    cases e : f x with
    | some y => exact ((h x y).mp e).symm
    | none =>
      cases t : g x with
      | none => rfl
      | some y => rw [(h x y).mpr t] at e; contradiction
  have c := ext u.hearings v.hearings (fun x y => (hu.1 x y).trans (hv.1 x y).symm)
  have b := ext u.losses v.losses (fun x y => (hu.2 x y).trans (hv.2 x y).symm)
  cases u; cases v; simp_all

def resolved (c : I → Option Nat) (b : I → Shares) :=
  (∀ i, PenaltyConsistency.court.possible (hearingOf (rs i)) (c i) ∧
    GuaranteeLossConsistency.model.possible (lossOf (rs i)) (b i) ∧
    (∀ v, (rs i).award = some v → c i = v) ∧
    (∀ v, (rs i).amount = some v → ((b i).bank : Int) = v)) ∧
  (∀ i j, court (refs i) (rs i) = court (refs j) (rs j) → c i = c j) ∧
  (∀ i j, bank (refs i) (rs i) = bank (refs j) (rs j) → b i = b j)

theorem complete_rows (ok : consistent refs rs) (good : ∀ i, legal (rs i)) :
    ∃ c b, resolved refs rs c b := by
  obtain ⟨c,law,cs⟩ := BookSync.uniform (fun i => court (refs i) (rs i)) (fun i => (rs i).award) id
    (fun x => PenaltyConsistency.court.possible ⟨x.2.history,x.2.cut,x.2.known,x.2.reading⟩)
    (fun i j => (ok i j).1) (fun i => (good i).1)
  obtain ⟨b,loss,bs⟩ := BookSync.uniform (fun i => bank (refs i) (rs i)) (fun i => (rs i).amount)
    (fun s : Shares => (s.bank : Int))
    (fun x => GuaranteeLossConsistency.model.possible ⟨x.2.history,x.2.cut,x.2.known,x.2.reading⟩)
    (fun i j => (ok i j).2) (fun i => (good i).2)
  exact ⟨c,b,fun i => ⟨(law i).1,(loss i).1,(law i).2,(loss i).2⟩,cs,bs⟩

def includeBase (f : I → Ref) : Option I → Ref
  | none => primary
  | some i => f i

theorem join (x : Row) :
    consistent (includeBase refs) (BookSync.extend x rs) ↔
      consistent refs rs ∧ ∀ i, agree primary x (refs i) (rs i) := by
  constructor
  · intro h
    exact ⟨fun i j => h (some i) (some j),fun i => h none (some i)⟩
  rintro ⟨pairs,h⟩ i j
  cases i <;> cases j
  · exact ⟨fun _ _ _ u v => Option.some.inj (u.symm.trans v),
      fun _ _ _ u v => Option.some.inj (u.symm.trans v)⟩
  · exact h _
  · rename_i i
    exact ⟨fun e _ _ u v => ((h i).1 e.symm _ _ v u).symm,
      fun e _ _ u v => ((h i).2 e.symm _ _ v u).symm⟩
  exact pairs _ _

end Obligations.Audit.BookCaseKey
