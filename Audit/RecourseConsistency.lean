import Obligations.SolidaryRecourse
import Obligations.Consistency

namespace Obligations.Audit.RecourseConsistency
open PluralObligation Recourse Consistency

structure History (P : Type) (n face : Nat) where
  parties : Parties P n
  shares : Division n face
  payer : Fin n
  paymentDay : Surety.Moment
  recovery : Recovery shares payer
  reimbursed : Fin n → Nat

private def external (h : History P n face) : External n face :=
  (Account.start _).post h.payer face

private theorem externalPaid (h : History P n face) :
    (external h).attributed h.payer = face ∧ (external h).remaining = 0 := by
  simp [external,Account.attributed,Account.start,Account.post,Account.creditable,
    Account.claimAmount,Account.remaining,Account.received]

/-- Валовая сумма и ошибка неделимого остатка устанавливаются отдельно
от уже полученных плательщиком возмещений. -/
private def scheduled (h : History P n face) (i : Fin n) : Option Nat :=
  if i = h.payer then some 0 else
    match h.recovery with
    | .ordinary => some (h.shares.amount i)
    | .loss failed _ missing _ =>
      if i = failed then some 0 else
        if missing % (n-1) = 0 then some (h.shares.amount i + missing / (n-1)) else none

theorem scheduled_eq (h : History P n face) (i : Fin n) :
    scheduled h i = h.recovery.gross i := by
  cases hr : h.recovery <;> simp [scheduled,Recovery.gross,hr]

private theorem sum_without (x : Fin n → Nat) (payer : Fin n) :
    sumMembers n (fun i => if i = payer then 0 else x i) + x payer = sumMembers n x := by
  induction n with
  | zero => exact Fin.elim0 payer
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) payer
    · simp [sumMembers,Fin.succ_ne_zero,Nat.add_comm]
    · have eq := ih (fun i => x i.succ) j
      simp [sumMembers,Ne.symm (Fin.succ_ne_zero j), Nat.add_assoc,eq]

/-- Невзысканный остаток распределён между всеми, кроме несостоятельного
содолжника, включая самого плательщика. Их добавочные доли покрывают
ровно потерю при её делимости в выбранной денежной единице. -/
theorem loss_conserved (failed : Fin n) (unpaid : Nat) (multiple : 2 ≤ n)
    (divides : unpaid % (n-1) = 0) :
    sumMembers n (fun i => if i = failed then 0 else unpaid / (n-1)) = unpaid := by
  let q := unpaid / (n-1)
  have total := sum_without (fun _ => q) failed
  rw [sumConstant] at total
  have units : (n-1) * q = unpaid := by
    have eq := Nat.mod_add_div unpaid (n-1)
    simpa [q,divides] using eq
  have size : n = (n-1) + 1 := by omega
  have allUnits : n * q = unpaid + q := by
    calc n * q = ((n-1) + 1) * q := congrArg (· * q) size
         _ = unpaid + q := by rw [Nat.add_mul,units,Nat.one_mul]
  change sumMembers n (fun i => if i = failed then 0 else q) = unpaid
  omega

inductive Finding (P : Type) where
  | externalBalance (amount : Nat)
  | internalClaim (result : Except String (Option (Obligation P Nat)))

structure Outcome (P : Type) (n : Nat) where
  externalBalance : Nat
  payer : P
  member : Fin n → P
  internalBalance : Fin n → Option Nat

def model : Model (History P n face) Unit Unit (Fin n) (Finding P) (Outcome P n) where
  admissible a := a.knownThrough.before a.cut = false ∧ a.cut.before a.history.paymentDay = false
  possible a o :=
    let h := a.history
    o.externalBalance = 0 ∧ o.payer = h.parties.member h.payer ∧ o.member = h.parties.member ∧
    (∀ i, o.internalBalance i = (scheduled h i).map (fun v => v - h.reimbursed i)) ∧
    (h.recovery = .ordinary → sumMembers n (fun i => (scheduled h i).getD 0) +
      h.shares.amount h.payer = face)
  derives a _ i f :=
    let h := a.history
    match f with
    | .externalBalance amount => amount = (external h).claimAmount i
    | .internalClaim r => r = afterFullPayment (external h) h.shares h.parties id h.payer i
        h.recovery (h.reimbursed i)
  satisfies o i f := match f with
    | .externalBalance amount => amount = o.externalBalance
    | .internalClaim r => r = match o.internalBalance i with
      | none => .error "Нужен порядок распределения остатка"
      | some amount => .ok (Money.paymentDuty (o.member i) o.payer id amount)
  gap a i := scheduled a.history i = none

theorem recourse_realizable : JointlyRealizable (model (P := P) (n := n) (face := face)) := by
  intro a _
  let h := a.history
  refine ⟨⟨0,h.parties.member h.payer,h.parties.member,
    fun i => (scheduled h i).map (fun v => v - h.reimbursed i)⟩,
    ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩,?_⟩
  · intro ordinary
    change h.recovery = .ordinary at ordinary
    have totals := (sum_without h.shares.amount h.payer).trans h.shares.covers
    have agree : (fun i => (scheduled h i).getD 0) = (fun i => if i = h.payer then 0 else h.shares.amount i) := by
      funext i
      by_cases same : i = h.payer <;> simp [scheduled,ordinary,same]
    change sumMembers n _ + h.shares.amount h.payer = face
    rw [← agree] at totals
    exact totals
  · intro _ i f proof
    cases f with
    | externalBalance b => exact proof.trans (externalPaid h).2
    | internalClaim r =>
      subst r
      change afterFullPayment (external h) _ _ _ _ _ _ _ = _
      cases hg : h.recovery.gross i <;>
        simp [model,afterFullPayment,(externalPaid a.history).1,scheduled_eq,h] at *
        <;> simp [hg,h] at * <;> rfl


theorem witness_reads_paid_book {a : Assessment (History P n face) Unit} {out : Outcome P n}
    (laws : ∀ rule i f, model.derives a rule i f → (model (face := face)).satisfies out i f)
    (book : External n face) (paid : book.attributed a.history.payer = face) (i : Fin n) :
    let h := a.history
    afterFullPayment book h.shares h.parties id h.payer i h.recovery (h.reimbursed i) =
      match out.internalBalance i with
      | none => .error "Нужен порядок распределения остатка"
      | some amount => .ok (Money.paymentDuty (out.member i) out.payer id amount) := by
  have law := laws () i (.internalClaim _) rfl
  change afterFullPayment (external a.history) _ _ _ _ _ _ _ = _ at law
  simpa only [afterFullPayment,paid,(externalPaid a.history).1] using law

theorem recourse_compatible : Compatible (model (P := P) (n := n) (face := face)) :=
  joint_implies_compatible _ recourse_realizable

end Obligations.Audit.RecourseConsistency
