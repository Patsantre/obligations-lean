import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionEmpty
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)

def detect : Plan :=
  distinct ((obligations old).bind fun x =>
    ((obligations new).filter fun y =>
      decide (code x.target = code y.target ∧ x.face ≠ y.face)).map fun y => (code x.target,y.face))

theorem detects (d : DebtId) (n : Nat) :
    (d,n) ∈ detect old new ↔
      ∃ x ∈ obligations old, ∃ y ∈ obligations new,
        code x.target = d ∧ code y.target = d ∧ x.face ≠ y.face ∧ y.face = n := by
  rw [detect,mem_distinct,Consistency.Composition.member_bind]
  constructor
  · rintro ⟨x,u,v⟩
    obtain ⟨y,k,e⟩ := List.mem_map.mp v
    obtain ⟨m,h⟩ := List.mem_filter.mp k
    obtain ⟨a,b⟩ := of_decide_eq_true h
    cases e
    exact ⟨x,u,y,m,rfl,a.symm,b,rfl⟩
  rintro ⟨x,u,y,v,rfl,e,h,rfl⟩
  exact ⟨x,u,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨v,decide_eq_true ⟨e.symm,h⟩⟩,rfl⟩⟩

def covers := ∀ p ∈ detect old new, p ∈ plan

theorem reduced (h : declared old new reg plan) (k : covers old new plan) :
    declared old new reg (detect old new) :=
  ⟨fun p m => h.1 p (k p m),h.2⟩

theorem redundant (h : declared old new reg plan) (d : DebtId) (n : Nat)
    (m : (d,n) ∈ plan) (no : amountFor (detect old new) d = none)
    (k : covers old new plan) :
    ∃ f, reg d = some (.sequence f) ∧ f.source ∈ obligations old ∧
      code f.source.target = d ∧ resize f n = f := by
  obtain ⟨f,e,a,u,v⟩ := h.1 _ m
  change code f.source.target = d at a
  by_cases eq : f.source.face = n
  · exact ⟨f,e,u,a,by rw [← eq]; rfl⟩
  have b := (detects old new d n).mpr ⟨_,u,_,v,a,a,eq,rfl⟩
  rw [listed _ _ _ _ (reduced _ _ _ _ h k) d n b] at no
  contradiction

theorem sameUpdate (h : declared old new reg plan) (k : covers old new plan) :
    update reg (detect old new) = update reg plan := by
  funext d
  cases a : amountFor (detect old new) d with
  | some n =>
    have b := listed _ _ _ _ h d n (k _ (selected _ _ _ a))
    rw [update,update,a,b]
  | none =>
    cases b : amountFor plan d with
    | none => rw [update,update,a,b]
    | some n =>
      obtain ⟨f,e,_,_,w⟩ := redundant _ _ _ _ h d n (selected _ _ _ b) a k
      simp [update,a,b,e,w]

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
