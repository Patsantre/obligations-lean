import Audit.AllocationCoordinates
import Audit.AllocationSplit

namespace Obligations.Audit.AllocationBook
open Consistency Composition Paragraphs AllocationSearch AllocationUses AllocationSecurity
open AllocationCoordinates
open ReturnCapacity (sum)
open GuaranteeResponseConsistency.Liability
variable {I H R J : Type} [DecidableEq I]

def special : Paragraph → Bool
  | ⟨.security,⟨4,_⟩⟩ | ⟨.security,⟨11,_⟩⟩ | ⟨.security,⟨19,_⟩⟩ | ⟨.security,⟨21,_⟩⟩ => true
  | _ => false

theorem classification : ParagraphReview.paragraphs.all
    (fun p => LocalVariants.fixed p == !special p) = true := rfl

theorem classified (p : Paragraph) : LocalVariants.fixed p = !special p := by
  exact (beq_iff_eq ..).mp (List.all_eq_true.mp classification p (ParagraphReview.covers p))

variable (ids : List I) (total : Nat) (base : Bounds I) (a : Assessment H R)

/-- Условия связи с денежной ведомостью. Для § 20 используется одна доля или все три доли
отдельного убытка, для § 22 — остаток к выплате. -/
inductive Standard : Use I H R → Prop where
  | fixed (u : Use I H R) : Valid u a → (u.active a → special u.number = false) → Standard u
  | penalty (i : I) (p : Projection H R PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading) :
      i ∈ ids → PenaltyConsistency.court.admissible (p a) → Standard (courtUse base i p)
  | surety (i : I) (p : Projection H R SuretyConsistency.FilingBounds Unit) :
      i ∈ ids → SuretyConsistency.filingModel.admissible (p a) → Standard (filing base i p)
  | loss (i : I) (p : Projection H R GuaranteeLossConsistency.History Unit) (r : Recipient) :
      i ∈ ids → GuaranteeLossConsistency.model.admissible (p a) → Standard (lossUse base i p r)
  | shares (i j k : I) (p : Projection H R GuaranteeLossConsistency.History Unit) :
      ids = [i,j,k] → GuaranteeLossConsistency.model.admissible (p a) →
      Standard (AllocationSplit.use base i j k p)
  | charge (i : I) (p : Projection H R Account Unit) :
      i ∈ ids → Standard (chargeUse base i p)

theorem one (u : Use I H R) (ok : Standard ids base a u)
    (simple : u.number ≠ ⟨.security,21⟩) :
    ∃ r, Represents ids total base u a [r] := by
  cases ok with
  | fixed u v f =>
    exact single ids total base u a v (fun h => by rw [classified,f h]; rfl)
  | penalty i p m v => exact ⟨_,sanction_ok ids total base i a p m v⟩
  | surety i p m _ => exact ⟨_,filing_ok ids total base i a p m⟩
  | loss i p r m v => exact ⟨_,loss_ok ids total base i a p r m v⟩
  | shares i j k p eq v => subst ids; exact ⟨_,AllocationSplit.represents base i j k p total a v⟩
  | charge => exact False.elim (simple rfl)

private theorem convert (u : Use I H R) (r : Bounds I)
    (h : Represents ids total base u a [r]) :
    ∃ rule : I → Rule, ∀ x, Fits ids base x → sum x ids = total →
      (Allows ids u a x ↔ ∀ i ∈ ids, (rule i).permits (x i)) := by
  refine ⟨fun i => .interval (r.low i) (r.high i),?_⟩
  intro x b t
  rw [h x b t]
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
  exact Iff.rfl

def choices (h : Account) : Rule :=
  let full := max h.interest h.sameDelayLoss + h.otherLoss
  let limited := min full (h.available.getD full)
  let f := full - h.credited
  let l := limited - h.credited
  match h.conduct with
  | .absenceOfIntentProved => .pair l l
  | .intentional | .absenceNotProvedInCourt => .pair f f
  | .unresolved => .pair l f

theorem choice_iff (h : Account) (n : Nat) :
    (choices h).permits n ↔ ∃ v ∈ AllocationCharge.amounts h, n = v - h.credited := by
  cases c : h.conduct <;> simp [choices,Rule.permits,AllocationCharge.amounts,c,or_and_right,exists_or]

theorem describe (u : Use I H R) (ok : Standard ids base a u) :
    ∃ rule : I → Rule, ∀ x, Fits ids base x → sum x ids = total →
      (Allows ids u a x ↔ ∀ i ∈ ids, (rule i).permits (x i)) := by
  cases ok with
  | fixed u v f =>
    obtain ⟨r,h⟩ := single ids total base u a v (fun h => by rw [classified,f h]; rfl)
    exact convert _ _ _ _ _ _ h
  | penalty i p m v => exact convert _ _ _ _ _ _ (sanction_ok ids total base i a p m v)
  | surety i p m _ => exact convert _ _ _ _ _ _ (filing_ok ids total base i a p m)
  | loss i p r m v => exact convert _ _ _ _ _ _ (loss_ok ids total base i a p r m v)
  | shares i j k p eq v =>
    subst ids
    exact convert _ _ _ _ _ _ (AllocationSplit.represents base i j k p total a v)
  | charge i p m =>
    refine ⟨fun k => if k = i then choices (p a).history else .interval (base.low k) (base.high k),?_⟩
    intro x b t
    rw [charge_ok ids total base i a p m x b t]
    constructor
    · rintro ⟨r,mem,fit⟩ k mk
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
      dsimp only
      split
      · rename_i eq
        subst k
        exact (choice_iff ..).mpr ⟨v,mv,(point_ok _ _ _ m _ b _).mp fit⟩
      · exact b k mk
    · intro all
      have q := all i m
      simp only [if_true,choice_iff] at q
      obtain ⟨v,mv,eq⟩ := q
      exact ⟨_,List.mem_map.mpr ⟨v,mv,rfl⟩,(point_ok _ _ _ m _ b _).mpr eq⟩

variable (uses : J → Use I H R)

theorem complete :
    (∃ o, Witness (AllocationUses.model ids total base a uses) a o) ↔
      ∃ x, Joint ids total base a uses x := by
  constructor
  · rintro ⟨o,w⟩
    exact ⟨o.1,(lift _ _ _ _ _ _).mpr ⟨o,rfl,w⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨o,_,w⟩ := (lift _ _ _ _ _ _).mp h
    exact ⟨o,w⟩

/-- Число применений не ограничено. В каждой проверяемой группе сохраняются
исходные границы всех сумм и общий итог. -/
theorem registry (std : ∀ j, Standard ids base a (uses j)) :
    (∃ o, Witness (AllocationUses.model ids total base a uses) a o) ↔
      ∀ js : List J, js.length ≤ max 3 (2 * ids.length) → Together ids total base a uses js := by
  rw [complete]
  exact finite_test ids total base a uses (fun j => describe _ _ _ _ _ (std j))

theorem intervals (d : ReturnCapacity.distinct ids)
    (std : ∀ j, Standard ids base a (uses j))
    (simple : ∀ j, (uses j).number ≠ ⟨.security,21⟩) :
    (∃ o, Witness (AllocationUses.model ids total base a uses) a o) ↔
      ∀ js : List J, js.length ≤ ids.length → Together ids total base a uses js := by
  rw [complete]
  exact small_groups ids total base a uses d (fun j => one _ _ _ _ _ (std j) (simple j))

theorem failure (std : ∀ j, Standard ids base a (uses j))
    (bad : ¬∃ o, Witness (AllocationUses.model ids total base a uses) a o) :
    ∃ js : List J, js.length ≤ max 3 (2 * ids.length) ∧ ¬Together ids total base a uses js :=
  conflict ids total base a uses (fun j => describe _ _ _ _ _ (std j))
    (fun h => bad ((complete ..).mpr h))

end Obligations.Audit.AllocationBook
