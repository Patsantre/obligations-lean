import Audit.BookOrderMixedInterHolderClaim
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

def distinctMarks : List (Path.Deed P) → Bool
  | [] => true
  | d :: ds => !(ds.map (mark ref)).contains (mark ref d) && distinctMarks ds

def review (ls : Lines P) (out : Setoff.Result P) :=
  both (constant (link b f && !qs.isEmpty && distinctMarks ref (Path.visible seen f) &&
    qs.all (fun q => validate f seen seen q out))) (inspect b ns ls f ref (Path.visible seen f))

def check := sparse (execute ns seen b xs.length [] xs (review ns seen b f ref qs))

def supported (r : Relation) :=
  ∃ ls out, Route ns seen b r [] xs ls out ∧
    (((linked b f ∧ (!qs.isEmpty) = true) ∧ distinctMarks ref (Path.visible seen f) = true) ∧
      ∀ q ∈ qs, validClaim f seen seen q out) ∧
    ∀ d ∈ Path.visible seen f, funded b ns ls f ref r d

theorem check_exact {r : Relation} (hr : chronological r) :
    (check ns seen b xs f ref qs).run r = true ↔ supported ns seen b xs f ref qs r := by
  simp only [check,sparse_exact _ hr,execute_exact _ _ _ hr _ _ _ _ rfl,review,both,
    constant,Bool.and_eq_true,link_exact,List.all_eq_true,validate_exact,inspect_exact _ _ _ _ _ hr,
    supported]

theorem consistent {r : Relation} (hr : chronological r)
    (p q : Claim P) (h : supported ns seen b xs f ref [p] r)
    (k : supported ns seen b xs f ref [q] r) (i : Nat)
    (m : inside p.part i) (n : inside q.part i) :
    p.roles = q.roles ∧ (p.part = q.part → p.amount = q.amount) := by
  obtain ⟨_,_,u,⟨_,a⟩,_⟩ := h
  obtain ⟨_,_,v,⟨_,c⟩,_⟩ := k
  obtain ⟨rfl,rfl⟩ := uniqueRoute hr u v
  obtain ⟨_,amt,t⟩ := a p (.head _)
  obtain ⟨_,amt',t'⟩ := c q (.head _)
  refine ⟨sameUnit _ _ _ _ _ t t' i m n,fun eq => ?_⟩
  unfold rest at amt amt'
  rw [eq] at amt
  exact Except.ok.inj (amt.symm.trans amt')

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)

def checkBoth (db : Journal String P) (log : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (rules : J → Constraint) (ids : List I) (js : List J) :=
  audit db log vs edge (plusTest rules (check ns seen b xs f ref qs)) ids (none :: js.map some)

theorem shared105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    checkBoth ns seen b xs f ref qs a.journal rows vs edge rules ids js = some true ↔
      ∃ r, fits ds policy vs edge rules r ∧ supported ns seen b xs f ref qs r := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [checkBoth,finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,k,c,all,w⟩
    exact ⟨r,⟨k,c,fun j => all (some j),w⟩,(check_exact _ _ _ _ _ _ _ c).mp (all none)⟩
  rintro ⟨r,⟨k,c,all,w⟩,ok⟩
  refine ⟨r,k,c,?_,w⟩
  rintro (_|j)
  · exact (check_exact _ _ _ _ _ _ _ c).mpr ok
  exact all j



end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
