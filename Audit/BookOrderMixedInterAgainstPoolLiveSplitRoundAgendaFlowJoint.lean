import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowCheck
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
variable (f : File P) (mode : AssignedSetoff.Reading) (test : State P → Bool)

def counter := neg (checkBook f mode test)
theorem counter_exact {r : Relation} (hr : chronological r) :
    (counter f mode test).run r = true ↔ ¬ supported f mode test r := by
  simp only [counter,neg,Bool.not_eq_true',← Bool.not_eq_true,check_exact _ _ _ hr,true_and]

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)

def checkBoth (db : Events.Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (checkBook f mode test)) ids (none :: js.map some)

theorem shared105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    checkBoth f mode test a.journal rows vs edge rules ids js = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ supported f mode test r := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [checkBoth,finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,k,c,all,w⟩
    exact ⟨r,⟨k,c,fun j => all (some j),w⟩,(check_exact _ _ _ c).mp (all none)⟩
  rintro ⟨r,⟨k,c,all,w⟩,ok⟩
  refine ⟨r,k,c,?_,w⟩
  rintro (_|j)
  · exact (check_exact _ _ _ c).mpr ok
  exact all j

local notation "F" => fits ds policy vs edge rules

def everywhere :=
  ∀ r, F r → supported f mode test r

def universal (db : Events.Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (counter f mode test)) ids
    (none :: js.map some) == some false

theorem universal105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    universal f mode test a.journal rows vs edge rules ids js = true ↔
      everywhere f mode test ds policy vs edge rules := by
  let c := plusTest rules (counter f mode test)
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  have ok : OrderAudit.ready a.journal rows vs ids = true := by simp [OrderAudit.ready,read_filed ds policy vs h]
  have no : universal f mode test a.journal rows vs edge rules ids js = true ↔
      ¬ audit a.journal rows vs edge c ids (none :: js.map some) = some true := by
    simp [universal,c,audit,ok]
  rw [no,finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · intro absent r fit
    apply Classical.byContradiction
    intro bad
    obtain ⟨ex,hr,all,w⟩ := fit
    apply absent
    refine ⟨r,ex,hr,?_,w⟩
    rintro (_|j)
    · exact (counter_exact _ _ _ hr).mpr bad
    exact all j
  rintro all ⟨r,ex,hr,run,w⟩
  have bad := (counter_exact _ _ _ hr).mp (run none)
  exact bad (all r ⟨ex,hr,fun j => run (some j),w⟩)

def certain (db : Events.Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  checkBoth f mode test db log vs edge rules ids js == some true &&
    universal f mode test db log vs edge rules ids js

theorem certain105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    certain f mode test a.journal rows vs edge rules ids js = true ↔
      (∃ r, F r) ∧ everywhere f mode test ds policy vs edge rules := by
  simp only [certain,Bool.and_eq_true,beq_iff_eq,
    shared105 _ _ _ _ _ _ _ _ h _ _ ci cj,
    universal105 _ _ _ _ _ _ _ _ h _ _ ci cj]
  constructor
  · rintro ⟨⟨r,m,_⟩,all⟩
    exact ⟨⟨r,m⟩,all⟩
  rintro ⟨⟨r,m⟩,all⟩
  exact ⟨⟨r,m,all r m⟩,all⟩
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
