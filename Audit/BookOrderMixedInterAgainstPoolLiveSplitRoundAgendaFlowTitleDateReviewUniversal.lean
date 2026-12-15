import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewStatus
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
namespace Review
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules

theorem status105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (f : CaseFile P) (mode : AssignedSetoff.Reading)
    (b : Basis) (xs : List (Item P)) (want : Option Issue) :
    verify a.journal rows vs edge rules ids js (status f mode b xs want) = true ↔
      (∃ r, F r) ∧ ∀ r, F r → outcome (evaluate f mode b xs r) = want := by
  let c := status f mode b xs want
  let bad := plusTest rules (neg c)
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  have ok : OrderAudit.ready a.journal rows vs ids = true := by simp [OrderAudit.ready,read_filed ds policy vs h]
  have no : audit a.journal rows vs edge bad ids (none :: js.map some) = some false ↔
      ¬ audit a.journal rows vs edge bad ids (none :: js.map some) = some true := by
    simp [audit,ok]
  have opposite {r : Relation} (hr : chronological r) :
      (neg c).run r = true ↔ ¬ outcome (evaluate f mode b xs r) = want := by
    simp only [neg,c,Bool.not_eq_true',← Bool.not_eq_true,status_exact _ _ _ _ _ hr,true_and]
  simp only [verify,Bool.and_eq_true,beq_iff_eq]
  rw [no,finite105 _ _ _ _ _ h _ _ ci full,finite105 _ _ _ _ _ h _ _ ci cj]
  apply and_congr Iff.rfl
  constructor
  · intro absent r fit
    obtain ⟨ex,hr,all,w⟩ := fit
    apply Classical.byContradiction
    intro fail
    apply absent
    refine ⟨r,ex,hr,?_,w⟩
    rintro (_|j)
    · exact (opposite hr).mpr fail
    exact all j
  rintro all ⟨r,ex,hr,pass,w⟩
  exact (opposite hr).mp (pass none) (all r ⟨ex,hr,fun j => pass (some j),w⟩)



theorem conflict105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (f : CaseFile P) (mode : AssignedSetoff.Reading)
    (b : Basis) (xs : List (Item P)) (id : String)
    (ok : verify a.journal rows vs edge rules ids js (status f mode b xs (some (.notice id))) = true) :
    (∃ r, F r) ∧ ∀ r, F r →
      let d := stamp (Dated.keys f) r
      ∃ l i x t w, Dated.sort d (Dated.rows f) = l ++ .act (i,.send x) :: t ∧
        Dated.run f d {} l = some w ∧ Dated.step f d w (.act (i,.send x)) = none ∧
        x.id = id ∧ conflict f d w i x := by
  obtain ⟨existsR,all⟩ := (status105 _ _ _ _ _ h ids js ci cj _ _ _ _ _).mp ok
  exact ⟨existsR,fun r fit => notice_conflict f mode r id (notice_origin _ _ _ _ r id (all r fit))⟩
end Review
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
