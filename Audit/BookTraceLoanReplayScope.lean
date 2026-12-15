import Audit.BookTraceLoanReplayLaw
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

namespace Replay
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (v : View)

open Normal

theorem sufficient {K : Type _} (k : J → K) (C : (I → Cash → Nat) → Prop)
    (rs : J → Report Party) (ok : ∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j))
    (h : detailed fs held atFile (fun j => suits v (rs j)) k (fun j => (rs j).result) C) :
    common fs held atFile cs v C := by
  obtain ⟨base,money,pairs⟩ := (detailed_exact ..).mp h
  exact (common_exact ..).mpr ⟨base,money,fun j =>
    (fits_exact ..).mpr ⟨rs j,ok j,pairs j j rfl rfl⟩⟩

theorem strongest (C : (I → Cash → Nat) → Prop) :
    common fs held atFile cs v C ↔
      ∃ (k : J → Option (Record Party)) (rs : J → Report Party),
        (∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j)) ∧
        detailed fs held atFile (fun j => suits v (rs j)) k (fun j => (rs j).result) C := by
  constructor
  · rintro ⟨rs,e,h⟩
    exact ⟨index fs atFile cs,rs,e,h⟩
  rintro ⟨k,rs,e,h⟩
  exact sufficient _ _ _ _ _ k C rs e h

theorem obstruction (j : J) (bad : fits v (fs (atFile j)) (cs j) = false)
    {K : Type _} (k : J → K) (C : (I → Cash → Nat) → Prop)
    (rs : J → Report Party) (ok : ∀ j, extract (fs (atFile j)) (cs j) = .ok (rs j)) :
    ¬detailed fs held atFile (fun i => suits v (rs i)) k (fun i => (rs i).result) C := by
  intro hit
  have h := (common_exact ..).mp (sufficient _ _ _ _ _ k C rs ok hit)
  exact Bool.false_ne_true (bad.symm.trans (h.2.2 j))

def catalogue (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  checkAll fs held (sourceOf atFile cs) (clean ∘ version cs) v test ids (families cs js)

theorem catalogue_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    catalogue fs held atFile cs v test ids js = true ↔
      common fs held (sourceOf atFile cs) (clean ∘ version cs) v (fun x => test x = true) := by
  rw [catalogue,checkAll,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ allFiles,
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
end Replay

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
