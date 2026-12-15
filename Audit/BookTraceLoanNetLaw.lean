import Audit.BookTraceLoanNetFile
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
open Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (r : Timing.Reading)

def exactFamily (C : (I → Cash → Nat) → Prop) :=
  ∃ rows : J → Row,
    (∀ j, sourced (fs (atFile j)) (cs j) r (rows j) ∧ faithful (rows j)) ∧
    Allocated.joint fs held atFile (fun j => Linked.brief (fs (atFile j)) (Timing.project r (cs j)))
      (fun _ => ()) (fun j => (rows j).query) (fun j => (rows j).result) C

theorem shared (rows : J → Row) (ok : ∀ j, faithful (rows j)) :
    compatibleClaims (fun _ => ()) (fun j => (rows j).query) (fun j => (rows j).result) := by
  intro i j _ same
  have a := (ok i).1
  have b := (ok j).2
  have e := same_question _ _ (ok i) (ok j) same
  simp only [floorAt,ceilingAt,a,b,e,Nat.max_self,Nat.min_self]
  exact Nat.le_add_right _ _

theorem family_exact (C : (I → Cash → Nat) → Prop) :
    exactFamily fs held atFile cs r C ↔ reconstructed fs held sarbash ∧ C (OriginTrace.totals fs) ∧
      ∀ j, checkRow (read (fs (atFile j)) (cs j) r) = true := by
  constructor
  · rintro ⟨rows,ok,h⟩
    obtain ⟨base,money,_⟩ := (Allocated.joint_exact _ _ _ _ _ _ _ _
      (fun j => ask_valid _ _ _ (ok j).1.2.2)).mp h
    exact ⟨base,money,fun j => (checkRow_exact ..).mpr ⟨rows j,ok j⟩⟩
  rintro ⟨base,money,all⟩
  have found j := (checkRow_exact ..).mp (all j)
  let rows := fun j => (found j).choose
  have ok (j) : sourced (fs (atFile j)) (cs j) r (rows j) ∧ faithful (rows j) := (found j).choose_spec
  exact ⟨rows,ok,(Allocated.joint_exact _ _ _ _ _ _ _ _ (fun j => ask_valid _ _ _ (ok j).1.2.2)).mpr
    ⟨base,money,shared rows (fun j => (ok j).2)⟩⟩

def verify (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test && js.all fun j => checkRow (read (fs (atFile j)) (cs j) r)

theorem verify_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allClaims : ∀ j, j ∈ js) :
    verify fs held atFile cs r test ids js = true ↔
      exactFamily fs held atFile cs r (fun x => test x = true) := by
  rw [verify,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    family_exact,and_assoc,List.all_eq_true]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j => h j (allClaims j),fun h j _ => h j⟩

end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
