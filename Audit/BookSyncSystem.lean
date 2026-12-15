import Audit.BookSyncMerge
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

variable (zs : I → Desk.Form String B) (held : I → Bool) (keys : I → K)
  (docs : I → Evidence String T) (a : Input) (d : Int)
local notation "rows₀" => fun i => BookPositive.summarize (zs i) (held i)

def together105 (o : SheetFor a) (k : Desk.Register) (index : K → Option (AssignedSetoff.Result String)) :=
  BookLedger.result a d o ∧ faithful zs keys index ∧
  ∃ (ps : I → Packet String B) (xs : I → FinalAnswers String),
    exactRegister (extend (readSheet a o) (fun i => row (ps i) (held i))) k ∧
    ∀ i, validForm (ps i) (zs i) ∧
      (∃ y, solves (ps i).fin (docs i) (ps i).terms y) ∧ BookPositive.fits zs docs a o i (xs i)

def solution := ∃ o k index, together105 zs held keys docs a d o k index

theorem read_all {o k index} (h : together105 zs held keys docs a d o k index) :
    BookPositive.archive zs held keys docs ∧ joined (mainRow d) rows₀ k ∧
    ∃ xs : I → FinalAnswers String, ∀ i, BookPositive.fits zs docs a o i (xs i) := by
  obtain ⟨res,faith,ps,xs,reg,all⟩ := h
  rw [actual_row a d o res] at reg
  exact ⟨⟨ps,k,index,faith,fun i => ⟨(all i).1,records reg (some i),(all i).2.1⟩⟩,
    ⟨fun i => row (ps i) (held i),fun i => (summary_exact ..).mpr ⟨ps i,(all i).1,rfl⟩,reg⟩,
    xs,fun i => (all i).2.2⟩

theorem unique105 {o p k l u v} (h : together105 zs held keys docs a d o k u)
    (g : together105 zs held keys docs a d p l v) : o = p ∧ k = l ∧ u = v :=
  ⟨(BookLedger.same_iff a d d o p h.1 g.1).mpr rfl,
    joined_unique _ _ _ _ (read_all _ _ _ _ _ _ h).2.1 (read_all _ _ _ _ _ _ g).2.1,
    unique_index _ _ _ _ h.2.1 g.2.1⟩

theorem system_iff (ha : BookSemantic.model.admissible a) :
    solution zs held keys docs a d ↔ BookPositive.archive zs held keys docs ∧
      d ∈ solutions a.history.rows ∧ (∀ i, timely a (zs i).fin) ∧
      ∀ i, Desk.agrees (some (mainRow d)) (BookPositive.summarize (zs i) (held i)) = true := by
  constructor
  · rintro ⟨o,k,index,h⟩
    obtain ⟨ok,j,xs⟩ := read_all _ _ _ _ _ _ h
    obtain ⟨mem,all⟩ := (family105 zs held keys docs a ha d ok).mp ⟨o,h.1,xs⟩
    exact ⟨ok,mem,all,(join_exact _ _ ((consistent_iff ..).mp ok).1).mp ⟨k,j⟩⟩
  rintro ⟨ok,mem,all,agree⟩
  obtain ⟨o,res,xs,fit⟩ := (family105 zs held keys docs a ha d ok).mpr ⟨mem,all⟩
  obtain ⟨k,rows,done,reg⟩ := (join_exact _ _ ((consistent_iff ..).mp ok).1).mpr agree
  obtain ⟨ps,_,index,faith,known⟩ := ok
  have eq : rows = fun i => row (ps i) (held i) := by
    funext i
    exact Option.some.inj ((done i).symm.trans ((summary_exact ..).mpr ⟨ps i,(known i).1,rfl⟩))
  rw [eq,← actual_row a d o res] at reg
  exact ⟨o,k,index,res,faith,ps,xs,reg,fun i => ⟨(known i).1,(known i).2.2,fit i⟩⟩

end Obligations.Audit.BookSync
