import Audit.BookOrderMixedInterWorlds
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
variable (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy

local notation "R" => Route ns seen b
local notation "A" => admitted ns seen b xs

def everywhere (test : Test P) :=
  ∀ r, F r → A r → ∃ lines out, R r [] xs lines out ∧ test lines out = true

def universal (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) (test : Test P) :=
  audit db log vs edge (plusTest rules (violation ns seen b xs test)) ids
    (none :: js.map some) == some false

theorem universal105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (test : Test P) :
    universal ns seen b xs a.journal rows vs edge rules ids js test = true ↔
      everywhere ns seen b xs ds policy vs edge rules test := by
  let c := plusTest rules (violation ns seen b xs test)
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  have ok : ready a.journal rows vs ids = true := by simp [ready,read_filed ds policy vs h]
  have no : universal ns seen b xs a.journal rows vs edge rules ids js test = true ↔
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
    · exact (violation_exact _ _ _ _ hr test).mpr ⟨clock,bad⟩
    exact all j
  rintro all ⟨r,ex,hr,run,w⟩
  obtain ⟨clock,bad⟩ := (violation_exact _ _ _ _ hr test).mp (run none)
  exact bad (all r ⟨ex,hr,fun j => run (some j),w⟩ clock)

variable {C V E : Type} (cs : List C) (view : Lines P → Setoff.Result P → C → Except E V)
abbrev Outcome (P : Type) := Lines P × Setoff.Result P
def sameValues (x y : Outcome P) :=
  ∀ c ∈ cs, ∃ v, view x.1 x.2 c = .ok v ∧ view y.1 y.2 c = .ok v

def model : Model Unit Unit Relation Unit Relation (Outcome P) where
  admissible _ := True
  possible _ x := ∃ r, F r ∧ R r [] xs x.1 x.2
  derives _ r _ u := F r ∧ A r ∧ u = r
  satisfies x _ u := ∃ y : Outcome P, R u [] xs y.1 y.2 ∧ sameValues cs view x y
  gap _ _ := ∃ r, F r ∧ A r ∧ ¬ ∃ y : Outcome P, R r [] xs y.1 y.2 ∧
    ∀ c ∈ cs, ∃ v, view y.1 y.2 c = .ok v

variable [DecidableEq V]
def sameTest (x : Outcome P) : Test P := fun ls out =>
  cs.all (fun c => equal (view x.1 x.2 c) (view ls out c))

theorem same_exact (x y : Outcome P) :
    sameTest cs view x y.1 y.2 = true ↔ sameValues cs view x y := by
  have eq (m n : Except E V) : equal m n = true ↔ ∃ z, m = .ok z ∧ n = .ok z := by
    cases m <;> cases n <;> simp [equal,eq_comm]
  simp [sameTest,List.all_eq_true,eq,sameValues]

def robust (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  query ns seen b xs db log vs edge rules ids js (fun ls out =>
    universal ns seen b xs db log vs edge rules ids js (sameTest cs view (ls,out)))

theorem robust105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    robust ns seen b xs cs view a.journal rows vs edge rules ids js = some true ↔
      JointlyRealizable (model ns seen b xs ds policy vs edge rules cs view) := by
  simp only [robust,cases105 _ _ _ _ _ _ _ _ _ h ids js ci cj,result,
    universal105 _ _ _ _ _ _ _ _ _ h ids js ci cj,everywhere]
  constructor
  · rintro ⟨r,fit,ls,out,run,ok⟩ _ _
    refine ⟨(ls,out),⟨r,fit,run⟩,?_⟩
    rintro u _ v ⟨f,clock,eq⟩
    subst v
    obtain ⟨ys,z,m,same⟩ := ok u f clock
    exact ⟨(ys,z),m,(same_exact cs view (ls,out) (ys,z)).mp same⟩
  intro joint
  obtain ⟨⟨ls,out⟩,⟨r,fit,run⟩,sat⟩ := joint ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  refine ⟨r,fit,ls,out,run,?_⟩
  intro u f clock
  obtain ⟨y,m,same⟩ := sat u () u ⟨f,clock,rfl⟩
  exact ⟨y.1,y.2,m,(same_exact cs view (ls,out) y).mpr same⟩

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
