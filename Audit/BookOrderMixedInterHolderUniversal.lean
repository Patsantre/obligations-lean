import Audit.BookOrderMixedInterHolderAudit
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
variable (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)
    (f : Path.File P) (ref : Path.Deed P → Nat) (qs : List (Claim P))

def counter := sparse (both (everyTime ns seen b xs) (neg (check ns seen b xs f ref qs)))

theorem counter_exact {r : Relation} (hr : chronological r) :
    (counter ns seen b xs f ref qs).run r = true ↔
      admitted ns seen b xs r ∧ ¬ supported ns seen b xs f ref qs r := by
  rw [counter,sparse_exact _ hr]
  simp only [both,neg,Bool.and_eq_true,every_exact,Bool.not_eq_true',← Bool.not_eq_true,
    check_exact _ _ _ _ _ _ _ hr]

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "A" => admitted ns seen b xs

def everywhere :=
  ∀ r, F r → A r → supported ns seen b xs f ref qs r

def universal (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (counter ns seen b xs f ref qs)) ids
    (none :: js.map some) == some false

theorem universal105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    universal ns seen b xs f ref qs a.journal rows vs edge rules ids js = true ↔
      everywhere ns seen b xs f ref qs ds policy vs edge rules := by
  let c := plusTest rules (counter ns seen b xs f ref qs)
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  have no : universal ns seen b xs f ref qs a.journal rows vs edge rules ids js = true ↔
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
    · exact (counter_exact _ _ _ _ _ _ _ hr).mpr ⟨clock,bad⟩
    exact all j
  rintro all ⟨r,ex,hr,run,w⟩
  obtain ⟨clock,bad⟩ := (counter_exact _ _ _ _ _ _ _ hr).mp (run none)
  exact bad (all r ⟨ex,hr,fun j => run (some j),w⟩ clock)


def certain (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  checkBoth ns seen b xs f ref qs db log vs edge rules ids js == some true &&
    universal ns seen b xs f ref qs db log vs edge rules ids js

theorem certain105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    certain ns seen b xs f ref qs a.journal rows vs edge rules ids js = true ↔
      (∃ r, F r ∧ A r) ∧ everywhere ns seen b xs f ref qs ds policy vs edge rules := by
  simp only [certain,Bool.and_eq_true,beq_iff_eq,
    shared105 _ _ _ _ _ _ _ _ _ _ _ _ h _ _ ci cj,
    universal105 _ _ _ _ _ _ _ _ _ _ _ _ h _ _ ci cj]
  constructor
  · rintro ⟨⟨r,m,ls,out,rt,_⟩,all⟩
    exact ⟨⟨r,m,allowed ns seen b xs rt⟩,all⟩
  rintro ⟨⟨r,m,a⟩,all⟩
  exact ⟨⟨r,m,all r m a⟩,all⟩
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
