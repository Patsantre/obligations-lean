import Audit.BookDocumentDecision
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition BookReadings BookChronology Identity
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookBankGap (result lo hi bounds realize distribute endpoints)
variable {Party I : Type} [DecidableEq Party] {r : Profile}

variable {Doc : Type} (docs : I → Inputs) (key : I → Doc)
def oneRecord (i j : I) (_ : Topic) := key i = key j

def compatibleDifferences :=
  ∀ i j n m, key i = key j → (docs i).difference = some n → (docs j).difference = some m → n = m

def oneBank := ∀ i j, key i = key j → (docs i).bank = (docs j).bank

theorem representative (one : oneBank docs key) (diffs : compatibleDifferences docs key)
    (live : ∀ i, ∃ t, allowed (docs i) t) (k : Doc) :
    ∃ t, ∀ i, key i = k → allowed (docs i) t := by
  by_cases seen : ∃ j n, key j = k ∧ (docs j).difference = some n
  · obtain ⟨j,n,id,hj⟩ := seen
    obtain ⟨t,lo,hi,fee,eq⟩ := live j
    refine ⟨t,?_⟩
    intro i hit
    unfold allowed
    rw [one i j (hit.trans id.symm)]
    exact ⟨lo,hi,fee,fun m h => (eq n hj).trans (diffs j i n m (id.trans hit.symm) hj h)⟩
  by_cases used : ∃ j, key j = k
  · obtain ⟨j,id⟩ := used
    obtain ⟨t,lo,hi,fee,_⟩ := live j
    refine ⟨t,?_⟩
    intro i hit
    unfold allowed
    rw [one i j (hit.trans id.symm)]
    exact ⟨lo,hi,fee,fun m h => False.elim (seen ⟨i,m,hit,h⟩)⟩
  exact ⟨⟨0,0,0⟩,fun i h => False.elim (used ⟨i,h⟩)⟩

variable (ds : I → Identity.Case String Party r)
def compatiblePenalties := ∀ i j, key i = key j → query (ds i) [] relief = query (ds j) [] relief →
  (docs i).penalty = (docs j).penalty

theorem record_exact (des : ∀ i, Describes (ds i) (docs i))
    (facts : consistentFacts ds (fun _ => [])) (one : oneBank docs key)
    (fee : ∀ i j, key i = key j → query (ds i) [] bank22 = query (ds j) [] bank22) :
    JointlyRealizable (together105 ds (oneRecord key)) ↔
      compatiblePenalties docs key ds ∧ compatibleDifferences docs key := by
  rw [arithmetic105 docs ds _ des facts]
  constructor
  · rintro ⟨x,ok,same⟩
    refine ⟨fun i j id eq => (same i j).1 ⟨id,eq⟩,?_⟩
    intro i j n m id hn hm
    have src : query (ds i) [] bank20 = query (ds j) [] bank20 := by
      rw [(des i).source,(des j).source,one i j id]
    have share := (same i j).2.1 ⟨id,src⟩
    have payment := (same i j).2.2 ⟨id,fee i j id⟩
    rw [← (ok i).2.2.2 n hn,← (ok j).2.2.2 m hm,share,payment]
  rintro ⟨penalty,diffs⟩
  have live (i) : ∃ t, allowed (docs i) t := by
    obtain ⟨x,h⟩ := nonempty_menu (ds i)
    exact ⟨project x,project_ok _ _ ((des i).exact x |>.mp h)⟩
  let pick := fun k => Classical.choose (representative docs key one diffs live k)
  refine ⟨fun i => pick (key i),fun i =>
    Classical.choose_spec (representative docs key one diffs live (key i)) i rfl,?_⟩
  intro i j
  exact ⟨fun h => penalty i j h.1 h.2,fun h => congrArg (fun k => (pick k).bankPart) h.1,
    fun h => congrArg (fun k => (pick k).fee) h.1⟩

end Obligations.Audit.BookFill.Documents
