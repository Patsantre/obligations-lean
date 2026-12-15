import Audit.BookOrderMixedInterHolderFormerSplit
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
variable (s : Sale P) (ns : Notices P) (b : Ledger P)

def left (p : Ticket P) (out : Setoff.Result P) :=
  (out.remaining s.source.target p.payment.stamp (.part s.part)).toOption

def assignedOnly (p : Ticket P) (x : Answer) (a c : Setoff.Result P) :=
  ∃ u v, left s p a = some u ∧ left s p c = some v ∧
    x.1.first = min u (amount p) ∧ x.1.second = 0 ∧ v + x.1.first = u

def inspectLine (p : Ticket P) (x : Answer) (a c : Setoff.Result P) : Bool :=
  match left s p a,left s p c with
  | some u,some v => decide (x.1.first = min u (amount p) ∧ x.1.second = 0 ∧ v + x.1.first = u)
  | _,_ => false

theorem line_exact (p : Ticket P) (x : Answer) (a c : Setoff.Result P) :
    inspectLine s p x a c = true ↔ assignedOnly s p x a c := by
  cases h : left s p a <;> cases k : left s p c <;> simp [inspectLine,h,k,assignedOnly]

def charged (r : Relation) (ps : Lines P) (p : Ticket P) (x : Answer) :=
  r (transfer s,point p) = true →
    ∃ a c, account b ns p.payment.stamp ps (some p) r a ∧
      account b ns p.payment.stamp (ps ++ [(p,x)]) (some p) r c ∧ assignedOnly s p x a c

def checkLine (ps : Lines P) (p : Ticket P) (x : Answer) :=
  earlier (transfer s) (point p)
    (readAtCut b ns p.payment.stamp ps (some p) fun a =>
      readAtCut b ns p.payment.stamp (ps ++ [(p,x)]) (some p) fun c =>
        constant (inspectLine s p x a c))
    (constant true)

theorem charge_exact {r : Relation} (hr : chronological r) (ps : Lines P) (p : Ticket P) (x : Answer) :
    (checkLine s ns b ps p x).run r = true ↔ charged s ns b r ps p x := by
  rw [checkLine,earlier_exact hr,charged]
  split
  · rename_i h
    simp only [h,forall_const,read_exact _ _ _ hr,constant,line_exact]
    exact ⟨fun ⟨a,u,c,v,k⟩ => ⟨a,c,u,v,k⟩,fun ⟨a,c,u,v,k⟩ => ⟨a,u,c,v,k⟩⟩
  rename_i h
  simp [h,constant]

def allocated (r : Relation) : Lines P → Lines P → Prop
  | _,[] => True
  | ps,z :: zs => charged s ns b r ps z.1 z.2 ∧ allocated r (ps ++ [z]) zs

def scan : Lines P → Lines P → Constraint
  | _,[] => constant true
  | ps,z :: zs => both (checkLine s ns b ps z.1 z.2) (scan (ps ++ [z]) zs)

theorem scan_exact {r : Relation} (hr : chronological r) (ps ls : Lines P) :
    (scan s ns b ps ls).run r = true ↔ allocated s ns b r ps ls := by
  induction ls generalizing ps with
  | nil => simp [allocated,scan,constant]
  | cons z zs ih => simp only [scan,both,Bool.and_eq_true,charge_exact _ _ _ hr,ih,allocated]
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
