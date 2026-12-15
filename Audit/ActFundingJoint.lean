import Audit.ActFundingBudget

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

variable (resolve : A → I) (ws : List (Wire K P A))

def model (T : Type) :=
  { ActPaymentModel.model K P I T with
    admissible := fun a => sound resolve a ws
    possible := fun a out => agrees a out ∧ conserved resolve a ws out }

variable (a : Case K P I T) (ok : sound resolve a ws)

theorem witness_iff (out : Answers K I T) :
    Witness (model resolve ws T) a out ↔ Witness (ActPaymentModel.model K P I T) a out :=
  ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,conserve resolve a ws ok out w⟩,w.2⟩⟩

theorem joint : JointlyRealizable (model resolve ws T) := by
  intro b h
  have good : sound resolve b ws := h
  obtain ⟨out,w⟩ := ActPaymentModel.joint b good.1
  exact ⟨out,(witness_iff _ _ _ good _).mpr w⟩

def merged (claims : A → T → ArchiveStatements.Claim) (i : I) (t : T) : ArchiveStatements.Claim :=
  fun x y => ∀ j, resolve j = i → claims j t x y

def reports (claims : A → T → ArchiveStatements.Claim) (out : Answers K I T) :=
  ∀ j t, let d := dates a (resolve j) t
         let x := result a (resolve j) t out
         claims j t x.choice (x.balances d.cut d.known)

theorem claims_iff (claims : A → T → ArchiveStatements.Claim) :
    (∃ out, Witness (model resolve ws T) a out ∧ reports resolve a claims out) ↔
      ∀ i, ArchivePeriods.Joint (a.history.src i) (events a i) (dates a i) (merged resolve claims i) := by
  rw [← ActPaymentModel.exact a ok.1 (merged resolve claims)]
  constructor
  · rintro ⟨out,w,h⟩
    refine ⟨out,(witness_iff _ _ _ ok out).mp w,?_⟩
    intro i t
    dsimp only [merged]
    intro j e
    subst i
    exact h j t
  · rintro ⟨out,w,h⟩
    exact ⟨out,(witness_iff _ _ _ ok out).mpr w,fun j t => h _ t j rfl⟩

def casesOf (aliases : List A) := RegistryIdentity.distinct (aliases.map resolve)

theorem no_repeat (xs : List I) : distinct (RegistryIdentity.distinct xs) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    rw [RegistryIdentity.distinct]
    split
    · exact ih
    · rename_i h
      exact ⟨fun m => h ((RegistryIdentity.mem_distinct ..).mp m),ih⟩

theorem total (out : Answers K I T) (w : Witness (model resolve ws T) a out)
    (aliases : List A) (atTime : I → T) (unit : K) :
    sum (inUnit a unit (spent atTime out)) (casesOf resolve aliases) ≤
      sum (ceiling unit) (wires a ws) := by
  have h := w.1.2.2 atTime unit (casesOf resolve aliases) (no_repeat _)
  exact Nat.le_trans h.1 h.2

end Obligations.Audit.ActFunding
