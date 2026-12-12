import Audit.CapitalTrace
import Audit.CapitalComplete

namespace Obligations.Audit.CapitalLedger
open Consistency Composition IndependentGuarantee Variation BeneficiaryLiability
open ReturnCapacity ReturnRegister CapitalCuts CapitalReview SettlementPaths
variable {K P : Type} [DecidableEq K]

theorem grows {α : Type} (date : α → Moment) (v : α → Nat) (xs : List α)
    (s t : Moment) (before : t.before s = false) : tally date v xs s ≤ tally date v xs t := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases h : s.before (date x) with
    | false =>
      simpa [tally,h,DatedObservations.le_trans h before] using Nat.add_le_add_left ih (v x)
    | true =>
      simp only [tally,List.foldr,h,if_true] at ih ⊢
      split <;> omega

variable (tr : RecoveryTrace K P) (ps : List (Posting K))

def credit (t : Moment) (k : K) := direct tr.credits t k + used ps t k
def due (t : Moment) (k : K) := gross tr.result.outlays t k - credit tr ps t k

theorem credit_split (t : Moment) (k : K) :
    credit tr ps t k = ReturnExposure.returned tr ps t k .principal +
      ReturnExposure.returned tr ps t k .surety := by
  unfold ReturnExposure.returned
  rw [Nat.add_add_add_comm,ReturnExposure.partition,ReturnExposure.partition]
  rfl

theorem bank (h : Legal tr.result.outlays tr.credits ps) (t : Moment) (k : K) :
    (ReturnExposure.pockets tr ps t k).bank =
      (ReturnExposure.paid tr.result.outlays t k - gross tr.result.outlays t k) + due tr ps t k := by
  have a : credit tr ps t k ≤ gross tr.result.outlays t k := h.2 t k
  have b : gross tr.result.outlays t k ≤ ReturnExposure.paid tr.result.outlays t k :=
    ReturnExposure.limit tr.payments t k
  have c := credit_split tr ps t k
  simp only [ReturnExposure.pockets,due]
  omega

def covered (t : Moment) :=
  tally RecoveryLine.atTime RecoveryLine.reimbursable tr.result.outlays t

theorem reconcile (h : Legal tr.result.outlays tr.credits ps) (t : Moment) :
    let roster := ids tr.result.outlays tr.credits
    sum (credit tr ps t) roster = amount tr.credits t ∧
    sum (due tr ps t) roster + amount tr.credits t = covered tr t := by
  let xs := ids tr.result.outlays tr.credits
  have d : distinct xs := nodup _
  have g : sum (gross tr.result.outlays t) xs = covered tr t := by
    have e := line_total tr.result.outlays xs d (fun _ => t)
      (fun i m => (mem_keys ..).mpr (List.mem_append_of_mem_left _ m))
    rw [← show sum (value (visible (fun _ => t))) tr.result.outlays =
      sum (gross tr.result.outlays t) xs from e]
    unfold covered
    generalize tr.result.outlays = ls
    clear e
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [sum,ih]
      cases a : t.before l.atTime <;> simp [value,visible,byTime,tally,a]
  have c : sum (credit tr ps t) xs = amount tr.credits t := by
    have e := row_total tr.credits xs d (fun _ => t) t
      (fun i m => (mem_keys ..).mpr (List.mem_append_of_mem_right _ m))
    have a : sum (cost (chosen (fun _ : K => t) t)) tr.credits = amount tr.credits t := by
      generalize tr.credits = rs
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        rw [sum,ih]
        cases b : t.before r.atTime <;> cases m : r.demand <;>
          simp [chosen,visible,cost,byTime,amount,b,m]
    have b := balanced _ ps t (fun p m => (h.1.2 p m).1)
    rw [h.1.1] at b
    change sum (used ps t) xs = _ at b
    unfold credit
    rw [add,b,Nat.add_comm,← a]
    exact e.symm
  refine ⟨c,?_⟩
  rw [← c,← g]
  exact sub _ _ _ (fun k _ => h.2 t k)

def interval (s t known : Moment) (k : K) :=
  let opening := due tr ps s k + (gross tr.result.outlays t k - gross tr.result.outlays s k)
  let cash := credit tr ps t k - credit tr ps s k
  let a : Date := ⟨(),t,known,()⟩
  Witness PaymentConsistency.distribution (pay opening a cash) (shares opening cash) ∧
  Witness PaymentDischargeConsistency.settlement (pay opening a cash) (settled opening cash) ∧
  (shares opening cash).first = cash ∧ settled opening cash .unapplied = 0 ∧
  settled opening cash (.debt .first) = due tr ps t k

theorem transition (h : Legal tr.result.outlays tr.credits ps) (s t known : Moment)
    (before : t.before s = false) (seen : known.before t = false) (k : K) :
    interval tr ps s t known k := by
  let opening := due tr ps s k + (gross tr.result.outlays t k - gross tr.result.outlays s k)
  let cash := credit tr ps t k - credit tr ps s k
  have g : gross tr.result.outlays s k ≤ gross tr.result.outlays t k :=
    grows _ _ _ s t before
  have d : direct tr.credits s k ≤ direct tr.credits t k := grows _ _ _ s t before
  have inc : credit tr ps s k ≤ credit tr ps t k :=
    Nat.add_le_add d (used_mono ps s t before k)
  have old : credit tr ps s k ≤ gross tr.result.outlays s k := h.2 s k
  have now : credit tr ps t k ≤ gross tr.result.outlays t k := h.2 t k
  have eq : opening = due tr ps t k + cash := by simp only [opening,due,cash]; omega
  have le : cash ≤ opening := by omega
  have w := dist opening cash ⟨(),t,known,()⟩ seen
  rw [Nat.min_eq_left le] at w
  refine ⟨w,SettlementPaths.final _ _ _ seen,?_,?_,?_⟩
  · exact Nat.min_eq_left le
  · exact show cash - min cash opening = 0 by omega
  · exact show opening - min cash opening = due tr ps t k by omega

abbrev Allocation := GuaranteeLossConsistency.History → Shares

/-- Выбор свидетеля одинаков для одинаковых входов § 20. Дополнительное
доказательство долей учитывается лишь при его допустимости. -/
theorem selector : ∃ f : Allocation, ∀ a, GuaranteeLossConsistency.model.admissible a →
    Witness GuaranteeLossConsistency.model a (f a.history) := by
  let base := fun h : GuaranteeLossConsistency.History =>
    (⟨h,DatedObservations.origin,DatedObservations.origin,()⟩ : Assessment _ Unit)
  let pick := fun h (ok : GuaranteeLossConsistency.model.admissible (base h)) =>
    GuaranteeLossConsistency.loss_realizable (base h) ok
  let _ := Classical.propDecidable
  let f : Allocation := fun h => if ok : GuaranteeLossConsistency.model.admissible (base h)
    then Classical.choose (pick h ok) else ⟨0,0,0⟩
  refine ⟨f,?_⟩
  intro a ok
  have v : GuaranteeLossConsistency.model.admissible (base a.history) := ok
  dsimp only [f]
  rw [dif_pos v]
  exact Classical.choose_spec (pick a.history v)

structure Common (known : Moment) (f : Allocation) : Prop where
  plan : Legal tr.result.outlays tr.credits ps
  cover : ∀ b ∈ tr.payments, Witness CoverExposure.cover
    ⟨TraceCover.payment b,b.atTime,known,()⟩ (TraceCover.answer b)
  totals : ∀ t, let roster := ids tr.result.outlays tr.credits
    sum (credit tr ps t) roster = amount tr.credits t ∧
    sum (due tr ps t) roster + amount tr.credits t = covered tr t
  change : ∀ s t : Moment, t.before s = false → known.before t = false →
    ∀ k, interval tr ps s t known k
  retained : ∀ t k, (ReturnExposure.pockets tr ps t k).bank =
    (ReturnExposure.paid tr.result.outlays t k - gross tr.result.outlays t k) + due tr ps t k
  loss : ∀ t k after anyway,
    let a := ReturnExposure.assessment tr ps known t k after anyway
    Witness CoverExposure.allocation a (f a.history)

theorem assemble (known : Moment) (h : Legal tr.result.outlays tr.credits ps) :
    ∃ f, Common tr ps known f := by
  obtain ⟨f,ok⟩ := selector
  refine ⟨f,h,fun b m => ((TraceCover.allRows tr known).2 b m).1,reconcile tr ps h,
    fun s t => transition tr ps h s t known,bank tr ps h,?_⟩
  intro t k after anyway
  apply ok
  refine ⟨?_,fun _ e => nomatch e⟩
  change min after (ReturnExposure.paid tr.result.outlays t k - anyway) ≤
    (ReturnExposure.pockets tr ps t k).total
  rw [ReturnExposure.balance tr ps h]
  omega

theorem iff_run (known : Moment) (ord : CapitalSweep.Newest tr.result.outlays.reverse) :
    creditedCapital tr.result.outlays.reverse tr.credits = .ok tr.returned ↔
    tr.returned = sum Reimbursement.amount tr.credits ∧ ∃ posts f, Common tr posts known f := by
  rw [CapitalComplete.exact_result _ _ ord]
  constructor
  · rintro ⟨⟨posts,h⟩,eq⟩
    exact ⟨eq,posts,assemble tr posts known h⟩
  · rintro ⟨eq,posts,f,w⟩
    exact ⟨⟨posts,w.plan⟩,eq⟩

theorem documents [DecidableEq P] (file : File K P) (m : Recourse K P) (known : Moment)
    (own : Bool) (h : file.recoveryTrace m known own = .ok tr) :
    ∃ posts f, Common tr posts known f :=
  ⟨_,assemble tr _ known (sound _ _ (CapitalTrace.reviewed file m known own tr h))⟩

end Obligations.Audit.CapitalLedger
