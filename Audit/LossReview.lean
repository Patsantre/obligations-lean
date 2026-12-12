import Audit.CreditorFaultConsistency
import Audit.FullDamagesFiles

namespace Obligations.Audit.LossReview
open Consistency Composition Damages CreditorConduct
open Surety (Moment)

variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (rows : List (Receipt K P)) (cut known : Moment) (loss : Loss)

def selected := CreditorConduct.select f.creditorConduct f.ref .allDamages cut

def adjustment (base : Loss) (prior : Nat) : Except (Issue K) Nat := do
  let some r ← selected f cut | return 0
  r.deduction f.ref f.market.currency cut known base.net prior

def reduce (base : Loss) (d : Nat) :=
  {base with furtherReduction404 := base.furtherReduction404+d}

theorem breakdown :
    f.assessLoss rows cut known = (do
      let (base,prior) ← f.itemize rows cut known
      return reduce base (← adjustment f cut known base prior)) := by
  cases a : f.itemize rows cut known with
  | error e => simp [File.assessLoss,a,bind,Except.bind]
  | ok pair =>
    obtain ⟨base,prior⟩ := pair
    cases b : selected f cut with
    | error e =>
      unfold selected at b
      simp [File.assessLoss,a,adjustment,selected,b,bind,Except.bind]
    | ok opt =>
      unfold selected at b
      cases opt with
      | none => simp [File.assessLoss,a,adjustment,selected,b,reduce,bind,Except.bind,pure,Except.pure]
      | some r =>
        cases c : r.deduction f.ref f.market.currency cut known base.net prior <;>
          simp [File.assessLoss,a,adjustment,selected,b,c,reduce,bind,Except.bind,pure,Except.pure]

theorem assessed_iff :
    f.assessLoss rows cut known = .ok loss ↔
      ∃ base prior d, f.itemize rows cut known = .ok (base,prior) ∧
        adjustment f cut known base prior = .ok d ∧ loss = reduce base d := by
  rw [breakdown]
  constructor
  · intro read
    cases a : f.itemize rows cut known with
    | error e => simp [a,bind,Except.bind] at read
    | ok pair =>
      obtain ⟨base,prior⟩ := pair
      cases b : adjustment f cut known base prior with
      | error e => simp [a,b,bind,Except.bind] at read
      | ok d =>
        simp [a,b,bind,Except.bind,pure,Except.pure] at read
        exact ⟨base,prior,d,rfl,b,read.symm⟩
  · rintro ⟨base,prior,d,a,b,rfl⟩
    simp [a,b,bind,Except.bind,pure,Except.pure]

def aligned (c : CreditorFaultConsistency.History K P) :=
  selected f cut = .ok (some c.review) ∧ c.review.ref = f.ref ∧
  c.review.currency = f.market.currency ∧
  (CreditorFaultConsistency.model K P).admissible ⟨c,cut,known,()⟩ ∧
  ∃ base, f.itemize rows cut known = .ok (base,c.prior) ∧ base.net = c.net

theorem credit (read : f.assessLoss rows cut known = .ok loss)
    (c : CreditorFaultConsistency.History K P) (linked : aligned f rows cut known c) :
    Witness (CreditorFaultConsistency.model K P) ⟨c,cut,known,()⟩
      (c.basis.power,c.net-loss.net) ∧
    loss.net = c.order.remaining ∧ c.prior + (c.net-loss.net) = c.order.base-loss.net := by
  obtain ⟨sel,ref,currency,valid,base,items,net⟩ := linked
  obtain ⟨_,deduction,total⟩ := CreditorFaultConsistency.power_and_amount c cut known valid
  rw [ref,currency] at deduction
  have adj : adjustment f cut known base c.prior = .ok (c.net-c.order.remaining) := by
    simp [adjustment,sel,net,deduction,bind,Except.bind]
  have eq := (assessed_iff f rows cut known _).mpr ⟨base,c.prior,_,items,adj,rfl⟩
  have bound : c.order.remaining ≤ c.net := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have value : loss.net = c.order.remaining := by
    rw [Except.ok.inj (read.symm.trans eq)]
    simp only [Loss.net,reduce] at net ⊢
    omega
  obtain ⟨⟨power,amount⟩,w⟩ := CreditorFaultConsistency.credit_realizable ⟨c,cut,known,()⟩ valid
  have wp : power = c.basis.power := w.1.1
  have wa : amount = c.net-c.order.remaining := w.1.2.1
  rw [wp,wa] at w
  rw [value]
  exact ⟨w,rfl,total.symm⟩

def basis : List Reason → Option CreditorFaultConsistency.Basis
  | [.sharedBreach a b c] => some (.shared a b c)
  | [.increasedLoss a b] => some (.increase a b)
  | [.couldMitigate a b c] => some (.mitigation a b c)
  | _ => none

/-- Выбирается только решение об общей сумме. Применимость проверяется
отдельно, в том числе дата осведомлённости об этом решении. -/
def candidate : Option (CreditorFaultConsistency.History K P) := do
  let (base,prior) ← (f.itemize rows cut known).toOption
  let some r ← (selected f cut).toOption | none
  if r.ref != f.ref || r.currency != f.market.currency then none else
    return ⟨r,← basis r.reasons,← r.order,base.net,prior⟩

theorem candidate_iff (c : CreditorFaultConsistency.History K P) :
    aligned f rows cut known c ↔
      candidate f rows cut known = some c ∧
        (CreditorFaultConsistency.model K P).admissible ⟨c,cut,known,()⟩ := by
  constructor
  · rintro ⟨sel,ref,currency,valid,base,items,net⟩
    have order : c.review.order = some c.order := valid.2.2.2.2.2.2.2.2.2.2.1
    have reasons : c.review.reasons = [c.basis.reason] := valid.1
    have reason : basis c.review.reasons = some c.basis := by
      rw [reasons]
      cases c.basis <;> rfl
    refine ⟨?_,valid⟩
    simp [candidate,items,sel,ref,currency,reason,order,net,Except.toOption,
      bind,Option.bind,pure]
  · rintro ⟨found,valid⟩
    cases items : f.itemize rows cut known with
    | error err => simp [candidate,items,Except.toOption] at found
    | ok pair =>
      obtain ⟨base,prior⟩ := pair
      cases sel : selected f cut with
      | error err => simp [candidate,items,sel,Except.toOption] at found
      | ok review =>
        cases review with
        | none => simp [candidate,items,sel,Except.toOption] at found
        | some r =>
          simp only [candidate,items,sel,Except.toOption,bind,Option.bind,pure] at found
          split at found
          · contradiction
          rename_i scope
          simp at scope
          split at found
          · contradiction
          dsimp only at found
          split at found
          · contradiction
          cases found
          exact ⟨sel,scope.1,scope.2,valid,base,items,rfl⟩

def position := (loss,loss.net - sumCredits rows .paidDamages)

theorem position_exact (read : f.entries cut known = .ok rows)
    (value : f.assessLoss rows cut known = .ok loss) :
    FullDamagesFiles.position f cut known = .ok (position rows loss) := by
  simp [FullDamagesFiles.position,position,read,value,bind,Except.bind,pure,Except.pure]

theorem legacy (read : f.entries cut known = .ok rows)
    (value : f.assessLoss rows cut known = .ok loss) (c : FullDamagesConsistency.History K P)
    (same : c.file = f)
    (valid : (FullDamagesConsistency.model K P (K × Nat)).admissible ⟨c,cut,known,()⟩) :
    Witness (FullDamagesConsistency.model K P (K × Nat)) ⟨c,cut,known,()⟩ (position rows loss) := by
  obtain ⟨full,transfer⟩ := FullDamagesFiles.legacy_exact ⟨c,cut,known,()⟩ valid Prod.mk (position rows loss)
  apply transfer.mpr
  rw [FullDamagesFiles.witness_exact _ full]
  change _ = FullDamagesFiles.position c.file cut known
  rw [same,position_exact _ _ _ _ _ read value]

end Obligations.Audit.LossReview
