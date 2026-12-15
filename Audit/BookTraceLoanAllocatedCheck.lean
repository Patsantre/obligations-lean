import Audit.BookTraceLoanAllocatedFile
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

namespace Allocated
open Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (r : Timing.Reading)

def common (C : (I → Cash → Nat) → Prop) :=
  ∃ rows : J → Row,
    (∀ j, sourced (fs (atFile j)) (cs j) r (rows j)) ∧
    joint fs held atFile (fun j => Linked.brief (fs (atFile j)) (Timing.project r (cs j)))
      (Replay.index fs atFile (Timing.project r ∘ cs)) (fun j => (rows j).query)
      (fun j => (rows j).result) C

theorem common_exact (C : (I → Cash → Nat) → Prop) :
    common fs held atFile cs r C ↔ reconstructed fs held sarbash ∧ C (totals fs) ∧
      ∀ j, testOne (fs (atFile j)) (cs j) r = true := by
  constructor
  · rintro ⟨rows,ok,h⟩
    obtain ⟨base,money,pairs⟩ := (joint_exact _ _ _ _ _ _ _ _
      (fun j => ask_valid _ _ _ (ok j).2.2)).mp h
    exact ⟨base,money,fun j => (one_exact ..).mpr ⟨rows j,ok j,pairs j j rfl rfl⟩⟩
  rintro ⟨base,money,all⟩
  have found j := (one_exact ..).mp (all j)
  let rows := fun j => (found j).choose
  have ok (j) : sourced (fs (atFile j)) (cs j) r (rows j) := (found j).choose_spec.1
  refine ⟨rows,ok,(joint_exact _ _ _ _ _ _ _ _ (fun j => ask_valid _ _ _ (ok j).2.2)).mpr
    ⟨base,money,?_⟩⟩
  intro i j keyEq qEq
  have a := fixed _ _ _ _ (ok i)
  have b := fixed _ _ _ _ (ok j)
  have e := Except.ok.inj (a.symm.trans ((congrArg Replay.replay keyEq).trans b))
  simp only at qEq ⊢
  rw [← e,← qEq]
  exact (found i).choose_spec.2

def check (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  testCash fs held ids test && js.all fun j => testOne (fs (atFile j)) (cs j) r

theorem check_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    check fs held atFile cs r test ids js = true ↔
      common fs held atFile cs r (fun x => test x = true) := by
  rw [check,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    common_exact,and_assoc,List.all_eq_true]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h j => h j (allContracts j),fun h j _ => h j⟩

def catalogue (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  check fs held (sourceOf atFile cs) (clean ∘ version cs) r test ids (families cs js)

theorem catalogue_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    catalogue fs held atFile cs r test ids js = true ↔
      common fs held (sourceOf atFile cs) (clean ∘ version cs) r (fun x => test x = true) := by
  rw [catalogue,check,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
    common_exact,and_assoc,List.all_eq_true]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine ⟨?_,fun h j _ => h j⟩
  intro h x
  obtain ⟨k,mem,a,b⟩ := represents atFile cs js allContracts x
  have p := h k mem
  simp only [Function.comp_apply,a,b] at p
  exact p
end Allocated
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
