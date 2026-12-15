import Audit.BookOrderMixedInterHolderFormerIntegrity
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
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
variable (s : Sale P) (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)
    (test : Record P → Bool)

def supported (r : Relation) :=
  admitted ns seen b xs r ∧ ∃ z, history s ns seen b xs r z ∧ test z = true

def check := sparse (both (everyTime ns seen b xs) (replay s ns seen b xs test))

theorem check_exact {r : Relation} (hr : chronological r) :
    (check s ns seen b xs test).run r = true ↔ supported s ns seen b xs test r := by
  simp only [check,sparse_exact _ hr,both,Bool.and_eq_true,every_exact,replay_exact _ _ _ _ _ hr,supported]

def counter := sparse (both (everyTime ns seen b xs) (neg (check s ns seen b xs test)))

theorem counter_exact {r : Relation} (hr : chronological r) :
    (counter s ns seen b xs test).run r = true ↔
      admitted ns seen b xs r ∧ ¬ supported s ns seen b xs test r := by
  rw [counter,sparse_exact _ hr]
  simp only [both,neg,Bool.and_eq_true,every_exact,Bool.not_eq_true',← Bool.not_eq_true,
    check_exact _ _ _ _ _ _ hr]

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)

def checkBoth (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (check s ns seen b xs test)) ids (none :: js.map some)

theorem shared105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    checkBoth s ns seen b xs test a.journal rows vs edge rules ids js = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ supported s ns seen b xs test r := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [checkBoth,finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,k,c,all,w⟩
    exact ⟨r,⟨k,c,fun j => all (some j),w⟩,(check_exact _ _ _ _ _ _ c).mp (all none)⟩
  rintro ⟨r,⟨k,c,all,w⟩,ok⟩
  refine ⟨r,k,c,?_,w⟩
  rintro (_|j)
  · exact (check_exact _ _ _ _ _ _ c).mpr ok
  exact all j



local notation "F" => fits ds policy vs edge rules
local notation "A" => admitted ns seen b xs

def everywhere :=
  ∀ r, F r → A r → supported s ns seen b xs test r

def universal (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (counter s ns seen b xs test)) ids
    (none :: js.map some) == some false

theorem universal105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    universal s ns seen b xs test a.journal rows vs edge rules ids js = true ↔
      everywhere s ns seen b xs test ds policy vs edge rules := by
  let c := plusTest rules (counter s ns seen b xs test)
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  have no : universal s ns seen b xs test a.journal rows vs edge rules ids js = true ↔
      ¬ audit a.journal rows vs edge c ids (none :: js.map some) = some true := by
    simp [universal,c,audit,ok]
  rw [no,finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · intro absent r fit clock
    apply Classical.byContradiction
    intro bad
    obtain ⟨ex,hr,all,w⟩ := fit
    apply absent
    refine ⟨r,ex,hr,?_,w⟩
    rintro (_|j)
    · exact (counter_exact _ _ _ _ _ _ hr).mpr ⟨clock,bad⟩
    exact all j
  rintro all ⟨r,ex,hr,run,w⟩
  obtain ⟨clock,bad⟩ := (counter_exact _ _ _ _ _ _ hr).mp (run none)
  exact bad (all r ⟨ex,hr,fun j => run (some j),w⟩ clock)


def certain (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  checkBoth s ns seen b xs test db log vs edge rules ids js == some true &&
    universal s ns seen b xs test db log vs edge rules ids js

theorem certain105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    certain s ns seen b xs test a.journal rows vs edge rules ids js = true ↔
      (∃ r, F r ∧ A r) ∧ everywhere s ns seen b xs test ds policy vs edge rules := by
  simp only [certain,Bool.and_eq_true,beq_iff_eq,
    shared105 _ _ _ _ _ _ _ _ _ _ _ h _ _ ci cj,
    universal105 _ _ _ _ _ _ _ _ _ _ _ h _ _ ci cj]
  constructor
  · rintro ⟨⟨r,m,adm,_⟩,all⟩
    exact ⟨⟨r,m,adm⟩,all⟩
  rintro ⟨⟨r,m,a⟩,all⟩
  exact ⟨⟨r,m,all r m a⟩,all⟩

end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
