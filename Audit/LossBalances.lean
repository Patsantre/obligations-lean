import Audit.SharedBalances

namespace Obligations.Audit.LossBalances
open Consistency Composition BalanceHistory SettlementPaths SettlementSeries
open IndependentGuarantee.BeneficiaryLiability GuaranteeLossConsistency
open Surety (Moment)

inductive Payee where | bank | principal | surety
  deriving DecidableEq

def portion (x : Shares) : Payee → Option Nat
  | .bank => some x.bank
  | .principal => some x.principal
  | .surety => some x.surety

variable (old : List Receipt) (xs : File Payee)
  (a : Assessment GuaranteeLossConsistency.History Unit)

def timeline := SharedBalances.model GuaranteeLossConsistency.model old xs portion

theorem joint : JointlyRealizable (timeline old xs) :=
  SharedBalances.registered old xs ⟨.security,19⟩ PUnit.unit portion

theorem exact (ok : (timeline old xs).admissible a) (x : Shares) :
    (∃ ys, Witness (timeline old xs) a (x,ys)) ↔
      feasible a.history.pockets a.history.loss x ∧
        ∀ v, a.history.established = some v → v = x := by
  constructor
  · rintro ⟨ys,w⟩
    exact w.1.1
  · intro h
    exact ⟨_,SharedBalances.lift _ old xs portion a ok x (loss_witness a ok.1 x h)⟩

/-- Платежи не решают за источник, какая из допустимых долей доказана. -/
theorem gap (ok : (timeline old xs).admissible a) :
    (timeline old xs).gap a () ↔
      ∃ x y u v, Witness (timeline old xs) a (x,u) ∧ Witness (timeline old xs) a (y,v) ∧ x ≠ y := by
  constructor
  · rintro ⟨noneSet,x,y,hx,hy,ne⟩
    obtain ⟨u,l⟩ := (exact old xs a ok x).mpr ⟨hx,by simp [noneSet]⟩
    obtain ⟨v,r⟩ := (exact old xs a ok y).mpr ⟨hy,by simp [noneSet]⟩
    exact ⟨x,y,u,v,l,r,ne⟩
  · rintro ⟨x,y,u,v,l,r,ne⟩
    have left := (exact old xs a ok x).mp ⟨u,l⟩
    have right := (exact old xs a ok y).mp ⟨v,r⟩
    refine ⟨?_,x,y,left.1,right.1,ne⟩
    cases e : a.history.established with
    | none => rfl
    | some z => exact False.elim (ne ((left.2 z e).symm.trans (right.2 z e)))

def received : File Payee → Nat
  | [] => 0
  | d :: ds => d.receipt.cash + received ds

theorem partition : amount xs .bank + amount xs .principal + amount xs .surety = received xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    unfold amount at *
    cases h : d.claim.purpose <;> simp [amount.MultipleSum,h,received] <;> omega

def totalAt (ys : SharedBalances.Rows Payee) (t : Moment) (f : Field) :=
  (ys .bank t f).getD 0 + (ys .principal t f).getD 0 + (ys .surety t f).getD 0

theorem conservation (x : Shares) (ys : SharedBalances.Rows Payee)
    (w : Witness (timeline old xs) a (x,ys)) (t : Moment) (past : a.cut.before t = false) :
    (∀ i f, (ys i t f).isSome = true) ∧
    totalAt ys t .opening = a.history.loss ∧
    totalAt ys t .credited + totalAt ys t .closing = a.history.loss ∧
    totalAt ys t .credited + totalAt ys t .excess = received (DocumentArchive.batch xs t) := by
  have eq : ys = SharedBalances.rows xs portion x a := w.1.2.1
  have loss : x.bank + x.principal + x.surety = a.history.loss := w.1.1.1.1
  subst ys
  constructor
  · intro i f
    cases i <;> cases f <;> simp [SharedBalances.rows,past,schedule,portion,ledger,result]
  · rw [← partition]
    simp only [totalAt,SharedBalances.rows,if_pos past,schedule,portion,ledger,result,
      Option.getD,cash]
    omega

theorem bankAgreement (ok : (timeline old xs).admissible a)
    (x : Shares) (ys : SharedBalances.Rows Payee)
    (w : Witness (timeline old xs) a (x,ys)) (t : Moment) (past : a.cut.before t = false) :
    let r := SettlementReview.Record.loss a.history
    let paid := cash xs .bank t
    ∃ out, Witness (SettlementReview.assessmentModel r paid (some x.bank))
      (onDate (SharedBalances.clock a) t) out ∧
      SettlementReview.original r paid (some x.bank) out = some x ∧ out.1 = ys .bank t :=
  SharedBalances.reconcile old xs (.loss a.history) (SharedBalances.clock a)
    portion .bank (fun _ => rfl) x ys ⟨ok.2.1,ok.1⟩ w t past

end Obligations.Audit.LossBalances
