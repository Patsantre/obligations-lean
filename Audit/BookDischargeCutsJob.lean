import Audit.BookDischargeCutsTrace
namespace Obligations.Audit.BookDischargeCuts
open Surety Surety.Change Surety.Lifecycle Surety.Deadline
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable (f : Facts K P) (p : ConsecutivePayments K P) (loss : Impairment)
  (day price demand : Nat)

local notation "B" => p.opening
local notation "Pay" => p.suretyPayment.day
local notation "T" => tranche f B
local notation "Old" => p.opening.loan.debtor

def sameParty (d : Nat) :=
  let s := f.succession.atDay Old d
  s.debtor = Old ∧ s.standing = .continues

def partyOK (d : Nat) :=
  let s := f.succession.atDay Old d
  decide (s.debtor = Old ∧ s.standing = .continues)

theorem partyExact (d : Nat) : partyOK f p d = true ↔ sameParty f p d := by
  simp only [partyOK,sameParty,decide_eq_true_eq]

def continuity :=
  (∀ u, f.succession = .debtTransfer u → ∀ d, d ≤ Pay → ¬ BookDischarge.endAt u d) ∧
  (∀ r ∈ f.refusals,
    let debtor := (f.succession.atDay Old r.offeredOn).debtor
    r.ends debtor p.opening.loan.creditor p.opening.terms.surety 1 day = true →
    r.ends debtor p.opening.loan.creditor p.opening.terms.surety 1 Pay = true) ∧
  (∀ a, f.change = some a → a.effectiveOn ≤ day →
    BookDischarge.approved (T).initial a day day = false → a.cappedIncreases = none →
    ∀ paid filed, min (BookDischarge.reduce (parts T day) .unsecuredFirst paid).secured filed =
      min filed (min (T).initial.principal (a.revised.principal-BookDischarge.total paid))) ∧
  (∀ acc, ({T with acceleration := acc} : Tranche).windowAt p.opening.calendar f.signed .absent day =
    (T).windowAt p.opening.calendar f.signed .untilActualPayment day)

theorem continuityOf (order : day ≤ Pay) (active : sameParty f p Pay) :
    continuity f p day := by
  refine ⟨?_,?_,?_,BookDischarge.maturity T p.opening.calendar f.signed day⟩
  · intro u e d le h
    have ended := BookDischarge.stays_ended (.debtTransfer u) Old d Pay le
      ((BookDischarge.ended_iff ..).mpr h)
    have ok := active.2
    rw [e,ended] at ok
    contradiction
  · intro r _ debtor h
    exact BookDischarge.refusal_persists _ _ _ _ _ _ _ h order
  · intro a e eff no cap paid filed
    have eq : T = {T with change := some a} := by simp [tranche,e]
    exact (congrArg (fun x => min (BookDischarge.reduce (parts x day) .unsecuredFirst paid).secured filed)
      eq).trans (unchanged T day a eff no cap paid filed)

def check :=
  partyOK f p day && partyOK f p Pay &&
  match p.post with
  | .error _ => false
  | .ok out => decide (0 < out.repeated) && verify f loss p out day price demand

def consistent :=
  sameParty f p day ∧ sameParty f p Pay ∧ continuity f p day ∧
  ∃ out, p.post = .ok out ∧ 0 < out.repeated ∧ trace f loss p out day price demand

theorem checkExact (order : day ≤ Pay) :
    check f p loss day price demand = true ↔ consistent f p loss day price demand := by
  simp only [check,Bool.and_eq_true,partyExact,consistent]
  cases p.post with
  | error _ => simp
  | ok out =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,Except.ok.injEq]
    constructor
    · rintro ⟨⟨a,b⟩,h,v⟩
      exact ⟨a,b,continuityOf _ _ _ order b,out,rfl,h,(verifyExact _ _ _ _ _ _ _ h).mp v⟩
    rintro ⟨a,b,_,_,rfl,h,t⟩
    exact ⟨⟨a,b⟩,h,(verifyExact _ _ _ _ _ _ _ h).mpr t⟩

end Obligations.Audit.BookDischargeCuts
