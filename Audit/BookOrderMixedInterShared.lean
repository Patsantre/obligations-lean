import Audit.BookOrderMixedInterAgreement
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
namespace Bridge
open BatchPayments (Debt)
variable (ks : Keys P) (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)

def compareBook (x : Extract P) (ls : Lines P) (out : Setoff.Result P) : Constraint where
  reads := Chain.pairs (entries x)
  run := fun r => Chain.clean (entries x) &&
    match verify ls out x.start (Chain.sort r (entries x)) with
    | none => false
    | some t => report ks seen ls out == some t
  stable := by
    intro f g h
    have eq := Chain.sort_local f g (entries x) (fun u m v n => h _
      ((Composition.member_bind ..).mpr ⟨u,m,List.mem_map_of_mem (fun z => (Chain.key u,Chain.key z)) n⟩))
    simp only [eq]

def agrees (x : Extract P) (ls : Lines P) (out : Setoff.Result P) (r : Relation) :=
  Chain.clean (entries x) = true ∧
  ∃ t, report ks seen ls out = some t ∧ Reconciled ls out x.start (Chain.sort r (entries x)) t ∧
    Chain.reflects (entries x) x.start (fun z => z == t) r

theorem compareBook_exact {r : Relation} (hr : chronological r) (x : Extract P)
    (ls : Lines P) (out : Setoff.Result P) :
    (compareBook ks seen x ls out).run r = true ↔ agrees ks seen x ls out r := by
  simp only [compareBook,agrees,Bool.and_eq_true]
  apply and_congr_right
  intro clean
  constructor
  · intro pass
    cases e : verify ls out x.start (Chain.sort r (entries x)) with
    | none => simp [e] at pass
    | some t =>
      have checked := (verify_exact ..).mp e
      refine ⟨t,by simpa [e] using pass,checked,?_⟩
      apply (Chain.review_exact _ _ _ hr).mp
      simp [Chain.review,clean,book_exact ls out checked]
  rintro ⟨t,val,h,_⟩
  simp [(verify_exact ..).mpr h,val]

def reconciliation : Constraint :=
  match extract ks ns seen b xs with
  | none => constant false
  | some x => sparse (both (compares (tracked xs x.stages))
      (execute ns seen b xs.length [] xs (compareBook ks seen x)))

def agreement (r : Relation) :=
  ∃ x, Source ks ns seen b xs x ∧ alignedKeys xs x.stages r ∧
    ∃ ls out, Route ns seen b r [] xs ls out ∧ agrees ks seen x ls out r

theorem reconcile_exact {r : Relation} (hr : chronological r) :
    (reconciliation ks ns seen b xs).run r = true ↔ agreement ks ns seen b xs r := by
  cases h : extract ks ns seen b xs with
  | none => simp [reconciliation,h,agreement,← extract_exact,constant]
  | some x =>
    simp only [reconciliation,h,sparse_exact _ hr,both,Bool.and_eq_true,compare_exact,
      execute_exact _ _ _ hr _ _ _ _ rfl,compareBook_exact _ _ hr,agreement,← extract_exact,
      Option.some.injEq,exists_eq_left']

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)

def checkBoth (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (reconciliation ks ns seen b xs)) ids (none :: js.map some)

theorem shared105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    checkBoth ks ns seen b xs a.journal rows vs edge rules ids js = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ agreement ks ns seen b xs r := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [checkBoth,finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,k,c,all,w⟩
    exact ⟨r,⟨k,c,fun j => all (some j),w⟩,(reconcile_exact _ _ _ _ _ c).mp (all none)⟩
  rintro ⟨r,⟨k,c,all,w⟩,ok⟩
  refine ⟨r,k,c,?_,w⟩
  rintro (_|j)
  · exact (reconcile_exact _ _ _ _ _ c).mpr ok
  exact all j

end Bridge
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
