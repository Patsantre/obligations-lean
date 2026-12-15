import Audit.BookOrderCompactPostingIdentitySuccessionPathResize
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

abbrev Plan := List (DebtId × Nat)
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)

def amountFor (d : DebtId) := (plan.find? fun p => decide (p.1 = d)).map Prod.snd

def update (d : DebtId) : Option (Material P) :=
  match reg d, amountFor plan d with
  | some (.sequence f), some n => some (.sequence (resize f n))
  | m, _ => m

def specified (d : DebtId) (n : Nat) :=
  ∃ f, reg d = some (.sequence f) ∧ code f.source.target = d ∧
    f.source ∈ obligations old ∧ (resize f n).source ∈ obligations new

def verify (p : DebtId × Nat) :=
  match reg p.1 with
  | some (.sequence f) => decide (code f.source.target = p.1 ∧
      f.source ∈ obligations old ∧ (resize f p.2).source ∈ obligations new)
  | _ => false

theorem verify_exact (p : DebtId × Nat) :
    verify old new reg p = true ↔ specified old new reg p.1 p.2 := by
  cases h : reg p.1 with
  | none => simp [verify,specified,h]
  | some m => cases m <;> simp [verify,specified,h]

theorem selected (d : DebtId) (n : Nat) (e : amountFor plan d = some n) :
    (d,n) ∈ plan := by
  induction plan with
  | nil => contradiction
  | cons p ps ih =>
    by_cases h : p.1 = d
    · simp [amountFor,List.find?,h] at e
      exact List.mem_cons.mpr (.inl (Prod.ext h.symm e.symm))
    exact .tail _ (ih (by simpa [amountFor,List.find?,h] using e))

def base := obligations old ++ (obligations new).filter fun c =>
  (amountFor plan (code c.target)).isNone

def declared :=
  (∀ p ∈ plan, specified old new reg p.1 p.2) ∧
  ∃ g, faithful (obligations new) [] [] g

def verified :=
  plan.all (verify old new reg) && checkIndex (obligations new) [] []

theorem verified_exact : verified old new reg plan = true ↔ declared old new reg plan := by
  simp only [verified,declared,Bool.and_eq_true,List.all_eq_true,verify_exact,exists_index]

theorem listed (h : declared old new reg plan) (d : DebtId) (n : Nat)
    (m : (d,n) ∈ plan) : amountFor plan d = some n := by
  obtain ⟨f,e,_,_,v⟩ := h.1 _ m
  obtain ⟨g,G⟩ := h.2
  have uniq (p : DebtId × Nat) (u : p ∈ plan) (a : p.1 = d) : p.2 = n := by
    obtain ⟨b,t,_,_,w⟩ := h.1 _ u
    rw [a,e] at t
    cases t
    have left := G.1 _ w
    have right := G.1 _ v
    exact congrArg Card.face (Option.some.inj (left.symm.trans right))
  clear h
  induction plan with
  | nil => contradiction
  | cons p ps ih =>
    by_cases z : p.1 = d
    · simp [amountFor,List.find?,z,uniq p (.head _) z]
    rcases List.mem_cons.mp m with rfl|u
    · exact False.elim (z rfl)
    simpa [amountFor,List.find?,z] using ih u (fun x i => uniq x (.tail _ i))

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
