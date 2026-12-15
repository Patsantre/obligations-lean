import Audit.BookDocumentOptions
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition BookReadings BookChronology Identity
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookBankGap (result lo hi bounds realize distribute endpoints)
variable {Party I : Type} [DecidableEq Party] {r : Profile}

structure Describes (f : Identity.Case String Party r) (b : Inputs) : Prop where
  exact : ∀ x, x ∈ menu f ↔ fitsDoc b x
  source : query f [] bank20 = ⟨bank20,PUnit.unit,BookBankGap.losses b.bank⟩

private theorem eq_loss {c d : BookBankGap.Case}
    (eq : (⟨bank20,PUnit.unit,BookBankGap.losses c⟩ : Question) =
      ⟨bank20,PUnit.unit,BookBankGap.losses d⟩) : c.loss = d.loss := by
  have inj (a b : Assessment GuaranteeLossConsistency.History Unit)
      (h : (⟨bank20,PUnit.unit,a⟩ : Question) = ⟨bank20,PUnit.unit,b⟩) : a = b := by
    injection h
  exact congrArg Assessment.history (inj _ _ eq)

private theorem eq_split {c d : BookBankGap.Case} (eq : c.loss = d.loss) (n : Nat) :
    distribute c n = distribute d n := by
  unfold distribute
  rw [eq]

variable (docs : I → Inputs) (connect : I → I → Topic → Prop)

def consistent (x : I → Choice) :=
  (∀ i, allowed (docs i) (x i)) ∧ ∀ i j,
    (connect i j .penalty → (docs i).penalty = (docs j).penalty) ∧
    (connect i j .distribution → (x i).bankPart = (x j).bankPart) ∧
    (connect i j .liability → (x i).fee = (x j).fee)

variable (ds : I → Identity.Case String Party r) (tie : I → I → Topic → Prop)

theorem arithmetic105 (des : ∀ i, Describes (ds i) (docs i))
    (facts : consistentFacts ds (fun _ => [])) :
    JointlyRealizable (together105 ds tie) ↔ ∃ x, consistent docs (linkedTopic ds tie) x := by
  rw [choices_exact ds tie facts]
  constructor
  · rintro ⟨y,mem,same⟩
    have fits (i) := ((des i).exact _).mp (mem i)
    refine ⟨fun i => project (y i),fun i => project_ok _ _ (fits i),fun i j => ⟨?_,?_,?_⟩⟩
    · exact fun link => (fits i).1.symm.trans ((same i j .penalty link).trans (fits j).1)
    · exact fun link => congrArg Shares.bank (same i j .distribution link)
    exact same i j .liability
  rintro ⟨x,ok,same⟩
  refine ⟨fun i => fromChoice (docs i) (x i),
    fun i => ((des i).exact _).mpr (construct _ _ (ok i)).1,?_⟩
  intro i j k link
  cases k
  · exact (same i j).1 link
  · have eq := eq_loss ((des i).source.symm.trans (link.2.trans (des j).source))
    exact (eq_split eq (x i).bankPart).trans (congrArg (distribute (docs j).bank) ((same i j).2.1 link))
  exact (same i j).2.2 link

end Obligations.Audit.BookFill.Documents
