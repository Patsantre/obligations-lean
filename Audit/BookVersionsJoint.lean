import Audit.BookVersionsSheet
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)
local notation "Rows" => menus docs link
local notation "Conn" => fun i j k => link i j k = true
variable (ds : I → Identity.Case String P r) (tie : I → I → Topic → Prop)
local notation "Actual" => linkedTopic ds tie
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits String P) → Prop)

private theorem sameLoss {a b : Inputs} (eq :
    (⟨bank20,PUnit.unit,BookBankGap.losses a.bank⟩ : Question) =
      ⟨bank20,PUnit.unit,BookBankGap.losses b.bank⟩) :
    a.bank.loss = b.bank.loss := by
  have inj (u v : Assessment GuaranteeLossConsistency.History Unit)
      (e : (⟨bank20,PUnit.unit,u⟩ : Question) = ⟨bank20,PUnit.unit,v⟩) : u = v := by
    injection e
  exact congrArg Assessment.history (inj _ _ eq)

theorem choices (des : ∀ i, Describes (ds i) (docs i)) :
    baseline ds tie ↔ ∃ x, consistent docs (Actual) x := by
  rw [picks_iff]
  constructor
  · rintro ⟨p,h,same⟩
    have ok i := ((des i).exact _).mp (h i)
    exact ⟨fun i => project (p i),fun i => project_ok _ _ (ok i),fun i j =>
      ⟨fun e => (ok i).1.symm.trans ((same i j .penalty e).trans (ok j).1),
        fun e => congrArg IndependentGuarantee.BeneficiaryLiability.Shares.bank
          (same i j .distribution e),same i j .liability⟩⟩
  rintro ⟨x,ok,eq⟩
  refine ⟨fun i => fromChoice (docs i) (x i),
    fun i => ((des i).exact _).mpr (construct _ _ (ok i)).1,?_⟩
  intro i j k rel
  cases k with
  | penalty => exact (eq i j).1 rel
  | liability => exact (eq i j).2.2 rel
  | distribution =>
    have e := sameLoss (a := docs i) (b := docs j)
      ((des i).source.symm.trans (rel.2.trans (des j).source))
    change BookBankGap.distribute (docs i).bank (x i).bankPart =
      BookBankGap.distribute (docs j).bank (x j).bankPart
    unfold BookBankGap.distribute
    rw [e,(eq i j).2.1 rel]

theorem joint105 (des : ∀ i, Describes (ds i) (docs i))
    (linked : ∀ i j k, link i j k = true ↔ linkedTopic ds tie i j k)
    (used : ∃ h, scope h) :
    JointlyRealizable (simultaneous105 ds edge scope tie) ↔
      BookPropagation.live Rows ∧ worldRanges ds edge scope := by
  have eq : (Conn) = linkedTopic ds tie :=
    funext fun i => funext fun j => funext fun k => propext (linked i j k)
  rw [simultaneous_exact _ _ _ _ used,← finite_iff,← picks_iff,choices docs ds tie des,
    exact_live,eq]

end Obligations.Audit.BookFill.Versions
