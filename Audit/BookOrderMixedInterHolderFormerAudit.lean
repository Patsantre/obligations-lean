import Audit.BookOrderMixedInterHolderFormerPortion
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

def fresh {X : Type} (id : X → Nat) : List X → Bool
  | [] => true
  | x :: ys => !(ys.map id).contains (id x) && fresh id ys

def readySale : Bool :=
  link b (chainFile s) && !seen.before s.proposal.move.effective &&
  decide (s.proposal.move.debtor ≠ s.proposal.move.fromParty ∧
    s.proposal.move.fromParty ≠ s.proposal.move.toParty ∧
    s.proposal.destination = .ordinary) &&
  fresh Prod.fst s.letters && fresh Prod.fst s.proofs && fresh Ticket.number xs &&
  xs.all (fun p => decide (0 < amount p ∧ p.payment.payment.first = s.source.target) &&
    !seen.before p.payment.stamp)

structure Record (P : Type) where
  paid : Queue P
  wrong : Queue P
  lines : Lines P
  out : Setoff.Result P

def history (r : Relation) (z : Record P) :=
  readySale s seen b xs = true ∧
  (∃ a, Path.possible seen seen (chainFile s) a) ∧
  Split s r xs z.paid z.wrong ∧ Route ns seen b r [] z.paid z.lines z.out ∧
  funded b ns z.lines (chainFile s) (fun _ => s.id) r (deed s) ∧ allocated s ns b r [] z.lines

def paths :=
  match Path.run seen seen (Path.chronological (chainFile s)) with
  | .error _ => false
  | .ok _ => true

theorem paths_exact : paths s seen = true ↔ ∃ a, Path.possible seen seen (chainFile s) a := by
  cases h : Path.run seen seen (Path.chronological (chainFile s)) <;>
    simp [paths,h,← Path.recover]

def replay (test : Record P → Bool) :=
  sparse (both (constant (readySale s seen b xs && paths s seen))
    (divide s xs fun paid wrong => execute ns seen b paid.length [] paid fun ls out =>
      both (inspect b ns ls (chainFile s) (fun _ => s.id) [deed s])
        (both (scan s ns b [] ls) (constant (test ⟨paid,wrong,ls,out⟩)))))

theorem replay_exact {r : Relation} (hr : chronological r) (test : Record P → Bool) :
    (replay s ns seen b xs test).run r = true ↔
      ∃ z, history s ns seen b xs r z ∧ test z = true := by
  simp only [replay,sparse_exact _ hr,both,Bool.and_eq_true,constant,paths_exact,
    divide_exact _ hr,execute_exact _ _ _ hr _ _ _ _ rfl,inspect_exact _ _ _ _ _ hr,
    List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,scan_exact _ _ _ hr]
  constructor
  · rintro ⟨⟨a,c⟩,paid,wrong,m,ls,out,u,v,w,k⟩
    exact ⟨⟨paid,wrong,ls,out⟩,⟨a,c,m,u,v.1,w⟩,k⟩
  rintro ⟨⟨paid,wrong,ls,out⟩,⟨a,c,m,u,v,w⟩,k⟩
  exact ⟨⟨a,c⟩,paid,wrong,m,ls,out,u,⟨v,fun _ => trivial⟩,w,k⟩

theorem deterministic {r : Relation} (hr : chronological r) {z y : Record P}
    (m : history s ns seen b xs r z) (n : history s ns seen b xs r y) : z = y := by
  cases z; cases y
  obtain ⟨_,_,u,v,_⟩ := m
  obtain ⟨_,_,w,t,_⟩ := n
  obtain ⟨rfl,rfl⟩ := unique u w
  obtain ⟨rfl,rfl⟩ := uniqueRoute hr v t
  rfl
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
