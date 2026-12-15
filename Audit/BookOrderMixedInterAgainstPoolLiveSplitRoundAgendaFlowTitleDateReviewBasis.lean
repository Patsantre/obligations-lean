import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewScan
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
abbrev Basis := String → Option Nat

def restitution (p : Posting P) (n : Nat) : Due P :=
  ⟨p.request.id,.refund,p.order.actual,p.request.sender,n⟩

def assess (b : Basis) (p : Posting P) : Except Issue Nat :=
  if p.credited then .ok 0 else
    match b p.request.id with
    | none => .error (.finding p.request.id)
    | some n => if n ≤ mistaken p then .ok n else .error (.cap p.request.id)

theorem assessed (b : Basis) (p : Posting P) (n : Nat) :
    assess b p = .ok n ↔ (p.credited = true ∧ n = 0) ∨
      (p.credited = false ∧ b p.request.id = some n ∧ n ≤ mistaken p) := by
  cases h : p.credited with
  | true => simp [assess,h,eq_comm (a := n) (b := 0)]
  | false =>
    cases t : b p.request.id with
    | none => simp [assess,h,t]
    | some m =>
      by_cases l : m ≤ mistaken p
      · simp [assess,h,t,l]; omega
      simp [assess,h,t,l]; omega

def line (p : Posting P) (n : Nat) : Allocation P :=
  ⟨[passThrough p,restitution p n],tender p - (onward p + n)⟩

theorem single (b : Basis) (p : Posting P) (n : Nat) (h : assess b p = .ok n) :
    face (line p n) = tender p ∧ n ≤ mistaken p ∧
    (0 < n → b p.request.id = some n ∧ onward p = 0 ∧ p.credited = false) := by
  have g := onward_le p
  have t : tender p = paid p + mistaken p := by cases e : p.credited <;> simp [paid,mistaken,e]
  have cap : n ≤ mistaken p := by
    rcases (assessed ..).mp h with ⟨_,rfl⟩|⟨_,_,a⟩ <;> omega
  refine ⟨?_,cap,?_⟩
  · simp only [face,line,due,passThrough,restitution,BatchPayments.sum]
    omega
  intro pos
  rcases (assessed ..).mp h with ⟨_,rfl⟩|⟨e,j,_⟩
  · omega
  simp [paid,e] at g
  exact ⟨j,g,e⟩

def allocate (b : Basis) : List (Posting P) → Except Issue (Allocation P)
  | [] => .ok {}
  | p :: ps =>
    match assess b p with
    | .error e => .error e
    | .ok n => match allocate b ps with
      | .error e => .error e
      | .ok a => .ok (join (line p n) a)

theorem allocated (b : Basis) (ps : List (Posting P)) (a : Allocation P)
    (h : allocate b ps = .ok a) :
    face a = BatchPayments.sum tender ps ∧
    ∀ d ∈ a.claims, ∃ p ∈ ps, ∃ n, assess b p = .ok n ∧
      (d = passThrough p ∨ d = restitution p n) := by
  induction ps generalizing a with
  | nil => cases h; exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    cases t : assess b p with
    | error => simp [allocate,t] at h
    | ok n =>
      cases e : allocate b ps with
      | error => simp [allocate,t,e] at h
      | ok y =>
        simp [allocate,t,e] at h
        subst a
        obtain ⟨eq,mem⟩ := ih _ e
        have u := (single _ _ _ t).1
        constructor
        · simp only [face,join,due_append,BatchPayments.sum] at eq u ⊢
          omega
        intro d m
        simp only [join,line,List.cons_append,List.nil_append,List.mem_cons] at m
        rcases m with l|l|l
        · exact ⟨p,.head _,n,t,.inl l⟩
        · exact ⟨p,.head _,n,t,.inr l⟩
        obtain ⟨q,m,j,k⟩ := mem d l
        exact ⟨q,.tail _ m,j,k⟩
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
