import Audit.BookYieldRegisterComplete
import Audit.BookLivingTests
namespace Obligations.Audit.BookLivingRegister
open MaintenancePayments MaintenanceConsistency PaymentAllocation Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

abbrev Dossier := History Nat Nat Nat
abbrev Wire := Transfer Nat Nat

inductive Result (α : Type) where
  | pending (reason : Issue)
  | known (x : α)
  deriving DecidableEq

def tag {α : Type} : Except Issue α → Result α
  | .ok x => .known x
  | .error err => .pending err

def read {α : Type} : Result α → Except Issue α
  | .known x => .ok x
  | .pending err => .error err

theorem readTag {α : Type} (x : Except Issue α) : read (tag x) = x := by cases x <;> rfl
theorem readExact {α : Type} (y : Result α) (x : Except Issue α) :
    read y = x ↔ y = tag x := by cases y <;> cases x <;> simp [read,tag]

structure Snapshot where
  payer : Nat
  recipient : Nat
  journal : Result Ledger
  first : Result Nat
  second : Result Nat
  deriving DecidableEq

def outcome (z : Snapshot) : Outcome Nat :=
  ⟨z.payer,z.recipient,fun i => read (match i with | .first => z.first | .second => z.second)⟩

variable (f : Dossier) (d : Nat)
def observed : Snapshot :=
  ⟨f.award.payer,f.award.recipient,tag (f.award.ledgerThrough f.transfers d),
    tag (due f d .first),tag (due f d .second)⟩

def hearing : Assessment (History Nat Nat Nat) Unit := ⟨f,⟨d,0⟩,⟨d,0⟩,()⟩

def visible := f.transfers.foldr (fun t n => visibleAmount t d + n) 0

def accounts (z : Snapshot) :=
  Witness maintenance (hearing f d) (outcome z) ∧
  read z.journal = f.award.ledgerThrough f.transfers d ∧
  ∀ l, z.journal = .known l → bookedTotal l = visible f d

theorem accountsExact (z : Snapshot) : accounts f d z ↔ z = observed f d := by
  have good : maintenance.admissible (hearing f d) := by
    change Surety.Moment.before ⟨d,0⟩ ⟨d,0⟩ = false
    simp [Surety.Moment.before]
  constructor
  · rintro ⟨w,k,_⟩
    have a : z.payer = f.award.payer := w.1.1
    have b : z.recipient = f.award.recipient := w.1.2.1
    have c : read z.first = due f d .first := w.1.2.2 .first
    have e : read z.second = due f d .second := w.1.2.2 .second
    rw [readExact] at c e k
    cases z
    simp_all [observed]
  rintro rfl
  obtain ⟨o,h⟩ := maintenance_realizable _ good
  have eq : o = outcome (observed f d) := by
    rcases o with ⟨p,r,m⟩
    have a : p = f.award.payer := h.1.1
    have b : r = f.award.recipient := h.1.2.1
    have k (s : Side) : m s = due f d s := h.1.2.2 s
    simp only [outcome,observed,Outcome.mk.injEq,a,b,true_and]
    funext s
    cases s <;> simp [k,readTag]
  refine ⟨eq ▸ h,readTag _,?_⟩
  intro l entry
  have posted := (readExact (.known l) (f.award.ledgerThrough f.transfers d)).mpr entry.symm
  exact ledger_conserves f d l posted.symm

end Obligations.Audit.BookLivingRegister
