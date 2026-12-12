import Audit.PluralConsistency
import Audit.RecourseConsistency
import Audit.JointComposition

namespace Obligations.Audit.SolidaryPaymentHistory
open Consistency PluralObligation Recourse
open PluralConsistency (cash eventsAt ledger)
open Account (ExternalEvent)

private theorem sum_credit (x : Fin n → Nat) (payer : Fin n) (amount : Nat) :
    sumMembers n (fun i => if payer = i then amount + x i else x i) = amount + sumMembers n x := by
  induction n with
  | zero => exact Fin.elim0 payer
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) payer
    · simp [sumMembers,Ne.symm (Fin.succ_ne_zero _),Nat.add_assoc]
    · simp [sumMembers,Fin.succ_ne_zero,ih,Nat.add_left_comm]

private theorem running_totals (es : List (ExternalEvent n)) (a : External n face)
    (credited : sumMembers n a.attributed = a.received) (total : a.received + a.remaining = face) :
    let b := es.foldl Account.afterEvent a
    sumMembers n b.attributed = b.received ∧ b.received + b.remaining = face := by
  induction es generalizing a with
  | nil => exact ⟨credited,total⟩
  | cons e es ih =>
    cases e with
    | demand | judgment => exact ih a credited total
    | satisfied i amount =>
      apply ih
      · change sumMembers n (fun j => if i = j then a.creditable i amount + a.attributed j else a.attributed j) =
          a.creditable i amount + a.received
        rw [sum_credit,credited]
      · have kept := a.conserved i amount
        change a.creditable i amount + a.received + (a.post i amount).remaining = face
        omega

theorem ledger_totals (h : PluralConsistency.History n) (cut : Surety.Moment) :
    let b := ledger h cut
    sumMembers n b.attributed = b.received ∧ b.received + b.remaining = h.face := by
  apply running_totals
  · exact (sumConstant n 0).trans (Nat.mul_zero n)
  · simp [Account.start,Account.received,Account.remaining]

theorem share_differences (paid burden : Fin n → Nat) :
    sumMembers n paid + sumMembers n (fun i => burden i - paid i) =
      sumMembers n burden + sumMembers n (fun i => paid i - burden i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i => paid i.succ) (fun i => burden i.succ)
    simp only [sumMembers]
    omega

/-- Общая недоплата относительно внутренних долей покрывает внешний остаток
и сумму превышений долей. Равенство не распределяет регресс по адресатам. -/
theorem shortfalls_cover_excess (h : PluralConsistency.History n) (cut : Surety.Moment)
    (shares : Division n h.face) :
    let b := ledger h cut
    sumMembers n (fun i => shares.amount i - b.attributed i) =
      b.remaining + sumMembers n (initialExcess b shares) := by
  let b := ledger h cut
  obtain ⟨credited,all⟩ := ledger_totals h cut
  have eq := share_differences b.attributed shares.amount
  change sumMembers n b.attributed = b.received at credited
  change b.received + b.remaining = h.face at all
  rw [credited,shares.covers] at eq
  change sumMembers n (fun i => shares.amount i - b.attributed i) =
    b.remaining + sumMembers n (fun i => b.attributed i - shares.amount i)
  omega

def other : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)

theorem pair_sum (x : Fin 2 → Nat) (i : Fin 2) :
    x i + x (other i) = sumMembers 2 x := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sumMembers,other]
  · have one : j = 0 := Fin.ext (by omega)
    subst j
    change x 1 + x 0 = x 0 + (x 1 + 0)
    omega

/-- Для пары избыток исполнения одного должника вычисляется независимо из
непокрытой внутренней доли другого и остатка перед внешним кредитором. -/
theorem excess_from_other_share (h : PluralConsistency.History 2) (cut : Surety.Moment)
    (shares : Division 2 h.face) (payer : Fin 2) :
    let b := ledger h cut
    initialExcess b shares payer = shares.amount (other payer) - b.attributed (other payer) - b.remaining := by
  let b := ledger h cut
  obtain ⟨credited,all⟩ := ledger_totals h cut
  have payments := (pair_sum b.attributed payer).trans credited
  have burdens := (pair_sum shares.amount payer).trans shares.covers
  change b.attributed payer + b.attributed (other payer) = b.received at payments
  change shares.amount payer + shares.amount (other payer) = h.face at burdens
  change b.received + b.remaining = h.face at all
  change b.attributed payer - shares.amount payer = _
  dsimp only
  change b.attributed payer - shares.amount payer = shares.amount (other payer) - b.attributed (other payer) - b.remaining
  omega

private def own (payer : Fin n) : ExternalEvent n → Prop
  | .satisfied i amount => i = payer ∨ amount = 0
  | _ => True

private theorem sole_credit (payer : Fin n) (a : External n face) (es : List (ExternalEvent n))
    (prior : a.attributed payer + a.remaining = face) (onlyPayer : ∀ e ∈ es, own payer e) :
    let b := es.foldl Account.afterEvent a
    b.attributed payer + b.remaining = face := by
  induction es generalizing a with
  | nil => exact prior
  | cons e es ih =>
    apply ih
    · have h := onlyPayer e (.head _)
      cases e with
      | demand | judgment => exact prior
      | satisfied i amount =>
        have accounted := a.conserved i amount
        change (a.post i amount).attributed payer + (a.post i amount).remaining = face
        change i = payer ∨ amount = 0 at h
        rcases h with rfl | rfl
        · simp only [Account.post,Account.attributed,List.foldr,if_pos rfl]
          change a.creditable i amount + a.attributed i + (a.post i amount).remaining = face
          omega
        · have zero : a.creditable i 0 = 0 := by simp [Account.creditable]
          have attr : (a.post i 0).attributed payer = a.attributed payer := by
            simp [Account.post,Account.attributed,zero]
          rw [attr]
          omega
    · exact fun x hx => onlyPayer x (.tail _ hx)

structure History (P : Type) (n face : Nat) extends RecourseConsistency.History P n face where
  multiple : 2 ≤ n
  grounds : Grounds
  events : List (Surety.Moment × ExternalEvent n)
  facts : Fin n → SeveralDebtors.ClaimFacts
  commonDefence : Prop

def outside (h : History P n face) : PluralConsistency.History n :=
  ⟨h.multiple,face,h.grounds,h.events,h.facts,h.commonDefence⟩

private def externalView : Projection (History P n face) Unit (PluralConsistency.History n) Unit :=
  ⟨outside,id⟩
private def internalView : Projection (History P n face) Unit (RecourseConsistency.History P n face) Unit :=
  ⟨History.toHistory,id⟩

private def linked (a : Assessment (History P n face) Unit) (x : PluralConsistency.Outcome n)
    (y : RecourseConsistency.Outcome P n) :=
  let h := a.history
  let book := ledger (outside h) a.cut
  x.balance = y.externalBalance ∧ x.balance = book.remaining ∧ book.attributed h.payer = face ∧
    ∀ i, afterFullPayment book h.shares h.parties id h.payer i h.recovery (h.reimbursed i) =
      match y.internalBalance i with
      | none => .error "Нужен порядок распределения остатка"
      | some amount => .ok (Money.paymentDuty (y.member i) y.payer id amount)

def pairModel {P : Type} {n face : Nat} := Composition.model (PluralConsistency.solidary (n := n))
  (RecourseConsistency.model (P := P) (face := face)) externalView internalView linked

/-- Предпосылки полного регресса проверяются по событиям внешнего дела.
К дате полного исполнения один должник передал достаточно; на срезе
отсутствуют положительные исполнения других должников. -/
def model (P : Type) (n face : Nat) :=
  {pairModel (P := P) (n := n) (face := face) with admissible := fun a =>
    let h := a.history
    let es := eventsAt (outside h) a.cut
    (pairModel (P := P) (n := n) (face := face)).admissible a ∧
    face ≤ (eventsAt (outside h) h.paymentDay).foldr (fun e rest => cash e + rest) 0 ∧
    (∀ e ∈ es, own h.payer e)}

private def totalAt (rows : List (Surety.Moment × ExternalEvent n)) (cut : Surety.Moment) :=
  ((rows.filter (fun row => !cut.before row.1)).map Prod.snd).foldr (fun e rest => cash e + rest) 0

private theorem total_increases (rows : List (Surety.Moment × ExternalEvent n)) (early late : Surety.Moment)
    (time : late.before early = false) : totalAt rows early ≤ totalAt rows late := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row rows ih =>
    cases a : early.before row.1 <;> cases b : late.before row.1 <;>
      simp only [totalAt,List.filter,List.map,List.foldr,a,b,Bool.not_false,Bool.not_true,if_true,
        if_false,Bool.false_eq_true] at ih ⊢
    · omega
    · change early.before row.1 = false at a
      change late.before row.1 = true at b
      simp [Surety.Moment.before] at a b time
      omega
    · omega
    · exact ih

/-- На фиксированном срезе возможность совместить все выводы проверяется
по двум величинам фактической книги, в том числе при платежах нескольких лиц. -/
theorem witness_iff_paid (a : Assessment (History P n face) Unit)
    (valid : pairModel.admissible a) :
    (∃ o, Composition.Witness pairModel a o) ↔
      let book := ledger (outside a.history) a.cut
      book.remaining = 0 ∧ book.attributed a.history.payer = face := by
  let book := ledger (outside a.history) a.cut
  constructor
  · intro ⟨⟨x,y⟩,⟨_,py,link⟩,_⟩
    exact ⟨link.2.1.symm.trans (link.1.trans py.1),link.2.2.1⟩
  · intro ⟨zero,paid⟩
    obtain ⟨x,px,lx⟩ := PluralConsistency.solidary_realizable (externalView a) valid.1
    obtain ⟨y,py,ly⟩ := RecourseConsistency.recourse_realizable (internalView a) valid.2
    have observed := lx () a.history.payer (.balance (book.claimAmount a.history.payer)) rfl
    change book.remaining = x.balance at observed
    have connect : linked a x y :=
      ⟨observed.symm.trans (zero.trans py.1.symm),observed.symm,paid,
        fun i => RecourseConsistency.witness_reads_paid_book (a := internalView a) ly book paid i⟩
    -- Извлекаем совместные выводы на этом срезе, сохраняя обе группы правил.
    refine ⟨(x,y),⟨px,py,connect⟩,?_⟩
    intro rule key f d
    cases rule with
    | inl rule =>
      cases key with
      | inl key => cases f with
        | inl f => exact lx rule key f d
        | inr _ => exact False.elim d
      | inr _ => cases f <;> exact False.elim d
    | inr rule =>
      cases key with
      | inr key => cases f with
        | inr f => exact ly rule key f d
        | inl _ => exact False.elim d
      | inl _ => cases f <;> exact False.elim d

theorem solidary_payment_realizable : JointlyRealizable (model P n face) := by
  intro a ⟨⟨externalValid,internalValid⟩,enough,sole⟩
  let h := a.history
  let book := ledger (outside h) a.cut
  obtain ⟨x,px,lx⟩ := PluralConsistency.solidary_realizable (externalView a) externalValid
  have monotone := total_increases h.events h.paymentDay a.cut internalValid.2
  have covered : face ≤ totalAt h.events a.cut := Nat.le_trans enough monotone
  have balance := px.2.1
  change x.balance = face - totalAt h.events a.cut at balance
  rw [Nat.sub_eq_zero_of_le covered] at balance
  have observed := lx () h.payer (.balance (book.claimAmount h.payer)) rfl
  change book.remaining = x.balance at observed
  have all := sole_credit h.payer (Account.start (Exposure.solidaryDebtors (face := face)))
    (eventsAt (outside h) a.cut) (by simp [Account.start,Account.remaining,Account.received,Account.attributed]) sole
  change book.attributed h.payer + book.remaining = face at all
  have paid : book.attributed h.payer = face := by omega
  exact (witness_iff_paid a ⟨externalValid,internalValid⟩).mpr ⟨observed.trans balance,paid⟩

/-! Отдельная модель позднейшей трактовки частичного регресса (§ 22).
У каждого из двух должников учитывается полученное им внутреннее возмещение
на выбранном срезе. -/
namespace PartialRecourse

structure File (P : Type) extends PluralConsistency.History 2 where
  parties : Parties P 2
  shares : Division 2 face
  reimbursed : Fin 2 → Nat

private def outsideView : Projection (File P) Unit (PluralConsistency.History 2) Unit :=
  ⟨File.toHistory,id⟩

structure Position (P : Type) where
  externalBalance : Nat
  members : Fin 2 → P
  due : Fin 2 → Nat

private def internal (P : Type) : Model (File P) Unit Unit (Fin 2) (Option (Obligation P Nat)) (Position P) where
  admissible _ := True
  possible a o :=
    let h := a.history
    let b := ledger h.toHistory a.cut
    o.externalBalance = b.remaining ∧ o.members = h.parties.member ∧
      ∀ i, o.due i = h.shares.amount (other i) - b.attributed (other i) - o.externalBalance - h.reimbursed i
  derives a _ i claim :=
    let h := a.history
    claim = betweenTwo (ledger h.toHistory a.cut) h.shares h.parties id i (other i) (h.reimbursed i)
  satisfies o i claim := claim = Money.paymentDuty (o.members (other i)) (o.members i) id (o.due i)
  gap _ _ := False

theorem other_distinct (i : Fin 2) : other i ≠ i := by
  refine Fin.cases (by decide) (fun j => ?_) i
  have eq : j = 0 := Fin.ext (by omega)
  subst j
  decide

private theorem internal_realizable : JointlyRealizable (internal P) := by
  intro a _
  let h := a.history
  let b := ledger h.toHistory a.cut
  refine ⟨⟨b.remaining,h.parties.member,fun i => initialExcess b h.shares i - h.reimbursed i⟩,
    ⟨rfl,rfl,fun i => congrArg (· - h.reimbursed i) (excess_from_other_share _ _ _ i)⟩,?_⟩
  intro _ i claim law
  exact law.trans (by simp [betweenTwo,other_distinct])

def model (P : Type) := Composition.model PluralConsistency.solidary (internal P)
  outsideView Projection.identity (fun _ x y => x.balance = y.externalBalance)

theorem partial_recourse_joint : JointlyRealizable (model P) := by
  apply Composition.joint_of_agreement _ _ _ _ _ PluralConsistency.solidary_realizable internal_realizable
  intro a x y _ _ px py
  have eq := px.2.1
  change x.balance = a.history.face - (eventsAt a.history.toHistory a.cut).foldr (fun e rest => cash e + rest) 0 at eq
  exact eq.trans ((PluralConsistency.ledger_remaining _ _).symm.trans py.1.symm)

theorem same_admissible (a : Assessment (File P) Unit) :
    (model P).admissible a ↔ PluralConsistency.solidary.admissible (outsideView a) :=
  ⟨And.left,fun h => ⟨h,trivial⟩⟩

/-- В двух направлениях положительные первичные регрессные суммы одновременно
невозможны, в том числе когда платили оба должника. -/
theorem one_direction (h : File P) (cut : Surety.Moment) (payer : Fin 2) :
    let b := ledger h.toHistory cut
    initialExcess b h.shares payer = 0 ∨ initialExcess b h.shares (other payer) = 0 := by
  let b := ledger h.toHistory cut
  have eq := excess_from_other_share h.toHistory cut h.shares payer
  change initialExcess b h.shares payer = h.shares.amount (other payer) - b.attributed (other payer) - b.remaining at eq
  change initialExcess b h.shares payer = 0 ∨ b.attributed (other payer) - h.shares.amount (other payer) = 0
  omega

/-- На общей области двух трактовок (полный платёж одним лицом, обычные доли)
обе функции дают то же требование с теми же сторонами и тем же возмещением. -/
theorem ordinary_full_agreement (h : File P) (cut : Surety.Moment) (payer : Fin 2)
    (paid : (ledger h.toHistory cut).attributed payer = h.face) (already : Nat) :
    let b := ledger h.toHistory cut
    afterFullPayment b h.shares h.parties id payer (other payer) .ordinary already =
      .ok (betweenTwo b h.shares h.parties id payer (other payer) already) := by
  have shares := (pair_sum h.shares.amount payer).trans h.shares.covers
  have diff : h.face - h.shares.amount payer = h.shares.amount (other payer) := by omega
  simp [afterFullPayment,betweenTwo,Recovery.gross,initialExcess,paid,other_distinct,diff,
    pure,Except.pure,bind,Except.bind]

end PartialRecourse

private def parties : Parties (Option (Fin 2)) 2 :=
  ⟨by decide,some,fun _ _ h => Option.some.inj h,none,fun _ h => by cases h⟩

private def sample (secondPayer : Fin 2) : Assessment (History (Option (Fin 2)) 2 10) Unit :=
  let h : History (Option (Fin 2)) 2 10 := {
    parties, shares := Division.equal 2 5, payer := 0, paymentDay := ⟨3,0⟩,
    recovery := .ordinary, reimbursed := fun i => if i = 1 then 2 else 0,
    multiple := by decide, grounds := {solidarityByLawOrContract := true},
    facts := fun _ => ⟨True,False,False⟩,commonDefence := False,
    events := [(⟨1,0⟩,.judgment 1 10),(⟨2,0⟩,.satisfied 0 6),
      (⟨3,0⟩,.satisfied secondPayer 7),(⟨4,0⟩,.satisfied 1 1)]}
  ⟨h,⟨4,0⟩,⟨4,0⟩,()⟩

private theorem sample_valid (i : Fin 2) : pairModel.admissible (sample i) :=
  ⟨⟨rfl,Or.inl rfl⟩,rfl,rfl⟩

theorem same_external_balance_different_recourse :
    (∃ o, Composition.Witness pairModel (sample 0) o) ∧
    ¬ (∃ o, Composition.Witness pairModel (sample 1) o) ∧
    (ledger (outside (sample 1).history) (sample 1).cut).remaining = 0 := by
  refine ⟨(witness_iff_paid _ (sample_valid 0)).mpr ⟨rfl,rfl⟩,?_,rfl⟩
  intro w
  have wrong := ((witness_iff_paid _ (sample_valid 1)).mp w).2
  exact (by decide : (6 : Nat) ≠ 10) wrong

theorem paid_book_claims :
    let a := sample 0
    let h := a.history
    let book := ledger (outside h) a.cut
    book.attributed 0 = 10 ∧ book.attributed 1 = 0 ∧
      afterFullPayment book h.shares h.parties id h.payer 1 h.recovery (h.reimbursed 1) =
        .ok (some ⟨some 1,some 0,.perform 3⟩) := by
  exact ⟨rfl,rfl,rfl⟩

/-- Отдельная трактовка частичного исполнения из Recourse.betweenTwo.
На срезе дня 2 внутреннего возмещения ещё не было. -/
theorem partial_payment_reading :
    let h := (sample 1).history
    let book := ledger (outside h) ⟨2,0⟩
    book.remaining = 4 ∧
    betweenTwo book h.shares h.parties id h.payer 1 0 =
      some ⟨some 1,some 0,.perform 1⟩ ∧
    afterFullPayment book h.shares h.parties id h.payer 1 h.recovery 0 =
      .error "Требуется полное исполнение одним должником" := by
  exact ⟨rfl,rfl,rfl⟩

/-- Три доли по 4: у двух исполнителей одновременно есть превышение,
а часть внешнего обязательства остаётся непогашенной. -/
theorem three_contributors_example :
    let h : PluralConsistency.History 3 := ⟨by decide,12,{solidarityByLawOrContract := true},
      [(⟨1,0⟩,.satisfied 0 5),(⟨2,0⟩,.satisfied 1 6)],fun _ => ⟨True,False,False⟩,False⟩
    let b := ledger h ⟨2,0⟩
    let shares := Division.equal 3 4
    b.remaining = 1 ∧ initialExcess b shares 0 = 1 ∧ initialExcess b shares 1 = 2 ∧
      sumMembers 3 (fun i => shares.amount i - b.attributed i) = 4 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SolidaryPaymentHistory
