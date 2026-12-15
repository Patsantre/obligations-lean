import Audit.BookOriginBuild
namespace Obligations.Audit.BookFill.Origin
open Consistency Composition BookReadings BookChronology Identity Documents
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable {P I : Type} [DecidableEq P] {r : Profile}

variable (src : I → Source P r)

def sameLedgers := ∀ i j, reference src i = reference src j → commonBank (src i).bank (src j).bank
def penalties := ∀ i j, linkedTopic (books src) (ties src) i j .penalty →
  (src i).penalty = (src j).penalty

theorem records_exact (facts : consistentFacts (books src) (fun _ => [])) (matching : sameLedgers src) :
    JointlyRealizable (together105 (books src) (ties src)) ↔
      penalties src ∧ compatibleDifferences (inputs src) (reference src) := by
  have one : oneBank (inputs src) (reference src) := fun i j id => data_eq (matching i j id)
  rw [arithmetic105 (inputs src) (books src) _ (fun i => (src i).describes) facts]
  constructor
  · rintro ⟨x,ok,same⟩
    refine ⟨fun i j => (same i j).1,?_⟩
    intro i j n m id hn hm
    have bank := data_eq (matching i j id)
    have dist : query (src i).book [] bank20 = query (src j).book [] bank20 := by
      rw [(src i).describes.source,(src j).describes.source]
      simp only [bank]
    have fee : query (src i).book [] bank22 = query (src j).book [] bank22 := by
      rw [(src i).fee,(src j).fee,bank]
    have share := (same i j).2.1 ⟨id,dist⟩
    have payment := (same i j).2.2 ⟨id,fee⟩
    rw [← (ok i).2.2.2 n hn,← (ok j).2.2.2 m hm,share,payment]
  rintro ⟨penalty,diffs⟩
  have live (i) : ∃ t, Documents.allowed (inputs src i) t := by
    obtain ⟨x,h⟩ := nonempty_menu (books src i)
    exact ⟨project x,project_ok _ _ (((src i).describes.exact x).mp h)⟩
  let pick := fun k => Classical.choose (representative (inputs src) (reference src) one diffs live k)
  refine ⟨fun i => pick (reference src i),fun i =>
    Classical.choose_spec (representative (inputs src) (reference src) one diffs live (reference src i)) i rfl,?_⟩
  intro i j
  exact ⟨penalty i j,fun h => congrArg (fun k => (pick k).bankPart) h.1,
    fun h => congrArg (fun k => (pick k).fee) h.1⟩

end Obligations.Audit.BookFill.Origin
