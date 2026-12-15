import Audit.BookCaseKeyFamily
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

def joint (o : SheetFor a) (k : Register) (index : K → Option (AssignedSetoff.Result String)) :=
  BookLedger.result a d o ∧ faithful zs keys index ∧
  ∃ (ps : I → Packet String B) (xs : I → FinalAnswers String),
    let refs := includeBase (fun i => fromPacket (ps i))
    let rs := BookSync.extend (readSheet a o) (fun i => row (ps i) (held i))
    exactRegister refs rs k ∧
    ∀ i, validForm (ps i) (zs i) ∧ (∃ y, solves (ps i).fin (docs i) (ps i).terms y) ∧
      BookPositive.fits zs docs a o i (xs i)

theorem recover {o k index} (h : joint zs held keys docs a d o k index) :
    ∃ rs, (∀ i, BookPositive.summarize (zs i) (held i) = some (rs i)) ∧
      exactRegister (includeBase (byFile zs)) (BookSync.extend (mainRow d) rs) k := by
  obtain ⟨res,_,ps,_,reg,all⟩ := h
  have eq : (fun i => fromPacket (ps i)) = byFile zs := funext fun i => trace _ _ (all i).1
  rw [eq,BookSync.actual_row _ _ _ res] at reg
  exact ⟨fun i => row (ps i) (held i),fun i => (summary_exact ..).mpr ⟨ps i,(all i).1,rfl⟩,reg⟩

theorem unique105 {o p k l u v} (left : joint zs held keys docs a d o k u)
    (right : joint zs held keys docs a d p l v) : o = p ∧ k = l ∧ u = v := by
  obtain ⟨x,h,r⟩ := recover _ _ _ _ _ _ left
  obtain ⟨y,g,s⟩ := recover _ _ _ _ _ _ right
  have eq : x = y := funext fun i => Option.some.inj ((h i).symm.trans (g i))
  subst y
  exact ⟨(BookLedger.same_iff _ _ _ _ _ left.1 right.1).mpr rfl,
    unique_register _ _ _ _ r s,unique_index _ _ _ _ left.2.1 right.2.1⟩

theorem joint_iff (ha : BookSemantic.model.admissible a) :
    (∃ o k index, joint zs held keys docs a d o k index) ↔
      criterion zs held keys docs a d (byFile zs) := by
  constructor
  · rintro ⟨o,k,index,h⟩
    obtain ⟨rs,read,reg⟩ := recover _ _ _ _ _ _ h
    obtain ⟨res,idx,ps,xs,_,all⟩ := h
    have auth (i) : supported (zs i).fin (docs i) := by
      have eq : (ps i).fin = (zs i).fin :=
        congrArg (fun u : Desk.Form String B => u.fin) (all i).1.1.1
      rw [← eq]
      obtain ⟨_,sol⟩ := (all i).2.1
      exact (execution_exact ..).mp sol.1
    exact ⟨(BookLedger.list_exact _ ha _).mpr ⟨o,res⟩,
      (shared _ _ _ _ _ res auth).mp ⟨xs,fun i => (all i).2.2⟩,auth,⟨index,idx⟩,rs,read,
      (register_iff ..).mp ⟨k,reg⟩⟩
  rintro ⟨mem,t,auth,⟨index,idx⟩,rs,read,pairs⟩
  obtain ⟨o,res⟩ := (BookLedger.list_exact _ ha _).mp mem
  obtain ⟨xs,fit⟩ := (shared _ _ _ _ _ res auth).mpr t
  obtain ⟨k,reg⟩ := (register_iff ..).mpr pairs
  have decoded (i) := (summary_exact ..).mp (read i)
  let ps := fun i => (decoded i).choose
  have good (i) : validForm (ps i) (zs i) ∧ row (ps i) (held i) = rs i := (decoded i).choose_spec
  have refs : byFile zs = fun i => fromPacket (ps i) :=
    funext fun i => (trace _ _ (good i).1).symm
  have rows : rs = fun i => row (ps i) (held i) := funext fun i => (good i).2.symm
  rw [refs,rows,← BookSync.actual_row _ _ _ res] at reg
  exact ⟨o,k,index,res,idx,ps,xs,reg,fun i =>
    ⟨(good i).1,local_solution _ _ _ (good i).1 (auth i),fit i⟩⟩

end Obligations.Audit.BookCaseKey
