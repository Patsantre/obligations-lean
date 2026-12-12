import Audit.PacketExposure
import Audit.PacketCoverTests

namespace Obligations.Audit.PacketExposureTests
open Consistency Composition IndependentGuarantee Variation PacketExposure PacketCoverTests
open CoverExposure (pockets restored)

def returned := {mandate with
  credits := some
    [("В1",⟨⟨25,1⟩,.principal,some "Т",30000⟩),("В1",⟨⟨25,1⟩,.principal,some "Т",30000⟩),
   ("В2",⟨⟨25,2⟩,.surety,some "Т",10000⟩)]}

def trace (b : Bool) : RecoveryTrace String String :=
  {book b with
  returned := 40000, credits :=
    [⟨⟨25,1⟩,.principal,some "Т",30000⟩,⟨⟨25,2⟩,.surety,some "Т",10000⟩]}

theorem computed (b : Bool) : (source b).recoveryTrace returned seen false = .ok (trace b) := by
  cases b <;> rfl

def history (b : Bool) : History String String :=
  {file := ⟨request b,returned,trace b,first b⟩,
   attributable := true,payableAnyway := 80000,
   restorations := [⟨1,⟨25,3⟩,.guarantor,20000⟩,⟨2,⟨25,4⟩,.principal,5000⟩]}

def atEnd (b : Bool) : Assessment (History String String) Unit := ⟨history b,seen,seen,()⟩

def small (b : Bool) : CoverArchive.History :=
  {atTime := paid,id := 0,payment := ⟨140000,if b then 140000 else 100000,0,{}⟩,
   archive := [⟨⟨⟨25,1⟩,.fromPrincipal⟩,4,30000⟩,⟨⟨⟨25,2⟩,.fromSurety⟩,2,10000⟩,
     ⟨⟨⟨25,3⟩,.toBank⟩,3,20000⟩,⟨⟨⟨25,4⟩,.toPrincipal⟩,5,5000⟩],
   attributable := true,payableAnyway := 80000}

theorem reduction (b : Bool) : archive (history b) = small b := by cases b <;> rfl

theorem read (b : Bool) : projection (atEnd b) = ⟨small b,seen,seen,()⟩ :=
  congrArg (fun h => (⟨h,seen,seen,()⟩ : Assessment CoverArchive.History Unit)) (reduction b)

theorem valid (b : Bool) : model.admissible (atEnd b) := by
  have p := PacketCoverTests.valid b
  refine ⟨⟨?_,?_⟩,(CoverArchive.review_iff _).mp ?_⟩
  · have time : (first b).atTime = paid := by cases b <;> rfl
    change PacketCover.model.admissible ⟨(history b).file,(first b).atTime,seen,()⟩
    rw [time]
    exact ⟨p.1,computed b,p.2.2⟩
  · cases b <;> rfl
  · rw [read]; cases b <;> decide

theorem actual (b : Bool) :
    ∃ o, Witness model (atEnd b) o ∧
      ∃ x, o.2 seen = some x ∧ x.1.1.proper = (if b then 140000 else 100000) ∧
        x.2.bank - 20000 + (x.2.principal - 5000) + x.2.surety = 35000 := by
  obtain ⟨o,w⟩ := joint _ (valid b)
  obtain ⟨p,h,eq⟩ := (Composition.witness_iff ..).mp w
  have line := PacketCover.attached (inputs (atEnd b)) _ p
  have after : seen.before (atEnd b).history.file.basis.atTime = false := by cases b <;> rfl
  obtain ⟨x,e,v⟩ := CoverArchive.atTime _ _ h seen rfl
  obtain ⟨y,g,same⟩ := eq seen after rfl
  cases Option.some.inj (e.symm.trans g)
  refine ⟨o,w,x,e,?_,?_⟩
  · rw [same,line.1]; cases b <;> rfl
  · have total := (CoverExposure.conservation _ _ v).1
    rw [read] at total
    have sum : x.2.bank - 20000 + (x.2.principal - 5000) + x.2.surety + 25000 = 60000 := by
      cases b <;> exact total
    omega

def current (b : Bool) := CoverArchive.snapshot (archive (history b)) seen

theorem amountsAgree (b : Bool) :
    (trace b).result.repaid = CoverExposure.returned (current b) ∧
    pockets (current b) = ⟨100000,30000,10000⟩ ∧ restored (current b) = 25000 ∧
    (trace b).result.regular = (if b then 140000 else 100000) := by
  unfold current
  rw [reduction]
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.PacketExposureTests
