import Audit.FiniteCharacter

namespace Obligations.Audit.Determined
open Consistency Paragraphs

def Unique (m : Model H R N C F O) :=
  ∀ a, m.admissible a → ∀ x y, Composition.Witness m a x → Composition.Witness m a y → x = y

def Exact (p : Paragraph) := ∀ args, Unique (instanceAt p args).model

private theorem boolEq {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem PersonalDefence_personalDefence : Exact ⟨.notion,0⟩ := by
  rintro ⟨Party,Act,eq,_⟩ a _ x y l r
  exact funext fun i => propext ((l.1 i).trans (r.1 i).symm)

private theorem PartialPerformance_partialOffer : Exact ⟨.notion,1⟩ := by
  rintro _ a _ x y l r
  have hl : PartialPerformanceConsistency.partialOffer.possible a x := l.1
  have hr : PartialPerformanceConsistency.partialOffer.possible a y := r.1
  cases x <;> cases y <;> first | rfl | skip
  all_goals simp only [PartialPerformanceConsistency.partialOffer] at hl hr
  all_goals first
    | exact False.elim (hl ⟨hr.1,hr.2.1⟩)
    | exact False.elim (hr ⟨hl.1,hl.2.1⟩)
    | exact False.elim (hl.2.2 _ hr.2.2.choose_spec)
    | exact False.elim (hr.2.2 _ hl.2.2.choose_spec)

private theorem Choice_alternative : Exact ⟨.notion,3⟩ := by
  rintro ⟨P,_⟩ a _ x y l r
  rcases l.1 with ⟨p,h⟩ | ⟨p,h⟩ <;> rcases r.1 with ⟨q,g⟩ | ⟨q,g⟩ <;>
    first | exact h.trans g.symm | contradiction

private theorem Choice_facultative : Exact ⟨.notion,4⟩ := by
  rintro ⟨Act,_⟩ a _ x y l r
  rcases l.1 with ⟨p,h⟩ | ⟨p,h⟩ <;> rcases r.1 with ⟨q,g⟩ | ⟨q,g⟩ <;>
    first | exact h.trans g.symm | contradiction

private theorem InKind_court : Exact ⟨.notion,5⟩ := by
  rintro ⟨Party,Act,_⟩ a _ x y l r
  exact (l.2 .record () _ rfl).trans (r.2 .record () _ rfl).symm

private theorem ProperPerformance_performance : Exact ⟨.performance,0⟩ := by
  rintro ⟨I,R,T,_⟩ a _ x y l r
  have hl : ProperPerformanceConsistency.performance.possible a x := l.1
  have hr : ProperPerformanceConsistency.performance.possible a y := r.1
  cases x <;> cases y <;> first | rfl | skip
  all_goals simp only [ProperPerformanceConsistency.performance] at hl hr
  all_goals first
    | exact False.elim (hl hr.2)
    | exact False.elim (hr hl.2)
    | exact False.elim (hl.1 hr.1)
    | exact False.elim (hr.1 hl.1)

private theorem Intercreditor_allocation : Exact ⟨.performance,1⟩ := by
  rintro _ a _ x y l r
  obtain ⟨⟨_,_⟩,_,_⟩ := x
  obtain ⟨⟨_,_⟩,_,_⟩ := y
  have one := (l.2 () .senior _ rfl).trans (r.2 () .senior _ rfl).symm
  have two := (l.2 () .junior _ rfl).trans (r.2 () .junior _ rfl).symm
  have three := (l.2 () .forward _ rfl).trans (r.2 () .forward _ rfl).symm
  simp only [IntercreditorConsistency.balance] at one two three
  cases one; cases two; cases three; rfl

private theorem PerformanceCost_transfer : Exact ⟨.performance,2⟩ := by
  rintro _ a _ x y l r
  obtain ⟨_,_,⟨⟨_,_,_,_⟩,_⟩⟩ := x
  obtain ⟨_,_,⟨⟨_,_,_,_⟩,_⟩⟩ := y
  congr 3
  · exact (l.2 () .debit _ rfl).symm.trans (r.2 () .debit _ rfl)
  · exact (l.2 () .fee _ rfl).symm.trans (r.2 () .fee _ rfl)
  · exact (l.2 () (.remaining .costs) _ rfl).symm.trans (r.2 () (.remaining .costs) _ rfl)
  · exact (l.2 () (.remaining .useInterest) _ rfl).symm.trans (r.2 () (.remaining .useInterest) _ rfl)
  · exact (l.2 () (.remaining .principal) _ rfl).symm.trans (r.2 () (.remaining .principal) _ rfl)
  · exact (l.2 () .delayInterest _ rfl).symm.trans (r.2 () .delayInterest _ rfl)
  · exact (l.2 () .surplus _ rfl).symm.trans (r.2 () .surplus _ rfl)

private theorem Unilateral_exercise : Exact ⟨.performance,3⟩ := by
  rintro ⟨P,A,_⟩ a _ x y l r
  have eff := (l.2 () .exercise (.effect _) rfl).symm.trans (r.2 () .exercise (.effect _) rfl)
  have fee : x.incurred = y.incurred := by
    cases h : UnilateralConsistency.assessedFee a.history a.cut.day a.reading with
    | some n => exact (l.2 () .payment (.fee n) h).trans (r.2 () .payment (.fee n) h).symm
    | none =>
      have gap : ∀ o, Composition.Witness UnilateralConsistency.exerciseModel a o → o.incurred = none := by
        intro o w
        apply w.1.2.2.1.mpr
        rw [← w.2 () .exercise (.effect _) rfl]
        cases hr : a.reading <;> simp [UnilateralConsistency.assessedFee,hr,and_assoc] at h ⊢
        exact h
      exact (gap x l).trans (gap y r).symm
  change UnilateralConsistency.Outcome.mk x.effective x.incurred = y
  rw [eff,fee]
  rfl

private theorem Recipient_recipient : Exact ⟨.performance,5⟩ := by
  rintro ⟨K,P,I,s,t,eq,eq_1,_⟩ a _ x y l r
  let f := a.history.file
  have accounts : ∃ d e n, (RecipientConsistency.recipient (t := t)).derives a () () (.accounts d e n) := by
    cases h : f.handover.visibleCredit a.cut.day with
    | none =>
      refine ⟨f.opening.debt t.contract,f.opening.debt (DesignatedPayment.other t.contract),0,?_⟩
      simp [RecipientConsistency.recipient,RecipientPayment.PaymentFile.asOf,show a.history.file = f from rfl,h,Except.map]
    | some event => exact ⟨_,_,_,RecipientPayment.receivedGoesToDesignatedDebt f _ _ h⟩
  obtain ⟨d,e,n,h⟩ := accounts
  have one := l.2 () () (.accounts d e n) h
  have two := r.2 () () (.accounts d e n) h
  cases x; cases y
  congr 1
  · exact (l.2 () () (.waiting _) rfl).trans (r.2 () () (.waiting _) rfl).symm
  · exact l.1.2.2.1.trans r.1.2.2.1.symm
  · exact one.1.trans two.1.symm
  · exact one.2.1.trans two.2.1.symm
  · exact one.2.2.trans two.2.2.symm

private theorem ThirdParty_payment : Exact ⟨.performance,6⟩ := by
  rintro ⟨K,P,I,s,t,eq,eq_1,_⟩ a _ x y l r
  let f := a.history.payment.file
  have posted : ∃ n, (ThirdPartyConsistency.paymentModel (t := t)).derives a () () (.seller n) := by
    cases h : f.handover.visibleCredit a.cut.day with
    | none =>
      refine ⟨(f.opening.debt t.contract).principal,?_⟩
      simp [ThirdPartyConsistency.paymentModel,RecipientPayment.PaymentFile.asOf,show a.history.payment.file = f from rfl,h,Except.map]
    | some event =>
      have result := RecipientPayment.receivedGoesToDesignatedDebt f _ _ h
      cases run : f.asOf a.cut.day with
      | error err => simp [run,Except.map] at result
      | ok receipt =>
        refine ⟨(receipt.after.debt t.contract).principal,?_⟩
        simp [ThirdPartyConsistency.paymentModel,show a.history.payment.file = f from rfl,run,Except.map]
  obtain ⟨n,h⟩ := posted
  have seller := (l.2 () () (.seller _) h).trans (r.2 () () (.seller _) h).symm
  have acquired := l.1.2.2.1
  rw [seller,← r.1.2.2.1] at acquired
  have payer := l.1.1
  rw [acquired,← r.1.1] at payer
  change ThirdPartyConsistency.Outcome.mk x.sellerPrincipal x.acquiredPrincipal x.payerPosition = y
  rw [seller,acquired,payer]
  rfl

private theorem DatedPayment_datedPayment : Exact ⟨.performance,7⟩ := by
  rintro _ a _ x y l r
  obtain ⟨u,v,hu,hv,allowed⟩ := l.1
  have read := fun s n (h : PaymentConsistency.distribution.satisfies x s n) =>
    r.2 .rule s n ⟨u,v,hu,hv,x,allowed,h⟩
  cases x; cases y
  exact PaymentAllocation.Amounts.mk.injEq .. |>.mpr ⟨(read .first _ rfl).symm,(read .second _ rfl).symm⟩

private theorem EarlyPerformance_early : Exact ⟨.performance,8⟩ := by
  rintro _ a _ x y l r
  cases x; cases y
  congr 1
  · exact (l.2 () .timing (.timing _) rfl).symm.trans (r.2 () .timing (.timing _) rfl)
  · exact (l.2 () .repeatedDemand (.answer _) rfl).symm.trans (r.2 () .repeatedDemand (.answer _) rfl)
  · exact (l.2 () .reviewRefusal (.answer _) rfl).symm.trans (r.2 () .reviewRefusal (.answer _) rfl)

private theorem Wire_bank : Exact ⟨.performance,9⟩ := by
  rintro ⟨K,P,I,B,L,s,eq,eq_1,_⟩ a _ x y l r
  have day := l.1.2.1.trans r.1.2.1.symm
  have debts := l.1.2.2
  rw [day] at debts
  cases x; cases y
  congr 1
  · exact l.1.1.trans r.1.1.symm
  · exact debts.trans r.1.2.2.symm

private theorem Currency_currency : Exact ⟨.performance,10⟩ := by
  rintro ⟨P,I,_⟩ a _ x y l r
  refine Prod.ext (l.1.1.trans r.1.1.symm) (Prod.ext (l.1.2.1.trans r.1.2.1.symm) ?_)
  have rate := l.1.2.2.1.trans r.1.2.2.1.symm
  have rubles := l.1.2.2.2
  rw [rate] at rubles
  change CurrencyConsistency.Outcome.mk x.2.2.rate x.2.2.rubles = y.2.2
  rw [rate,rubles,← r.1.2.2.2]

private theorem UseInterest_period : Exact ⟨.performance,11⟩ := by
  rintro ⟨K,P,I,s,eq,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem Maintenance_maintenance : Exact ⟨.performance,12⟩ := by
  rintro ⟨P,B,L,eq,_⟩ a _ x y l r
  cases x; cases y
  congr 1
  · exact l.1.1.trans r.1.1.symm
  · exact l.1.2.1.trans r.1.2.1.symm
  · exact funext fun s => (l.1.2.2 s).trans (r.1.2.2 s).symm

private theorem Payment_distribution : Exact ⟨.performance,14⟩ := by
  rintro _ a _ x y l r
  exact a.history.order.shares_unique _ _ _ _ l.1 r.1

private theorem Plural_several : Exact ⟨.performance,17⟩ := by
  rintro ⟨n,_⟩ a _ x y l r
  exact funext fun i => (l.1.2 i).trans (r.1.2 i).symm

private theorem Plural_solidary : Exact ⟨.performance,18⟩ := by
  rintro ⟨n,_⟩ a _ x y l r
  have eq := l.1.2.1.trans r.1.2.1.symm
  have passes := l.1.2.2
  rw [eq] at passes
  cases x; cases y
  congr 1
  · exact funext fun i => funext fun n => propext ((passes i n).trans (r.1.2.2 i n).symm)

private theorem Recourse_recourse : Exact ⟨.performance,21⟩ := by
  rintro ⟨P,n,face,_⟩ a _ x y l r
  cases x; cases y
  congr 1
  · exact l.1.1.trans r.1.1.symm
  · exact l.1.2.1.trans r.1.2.1.symm
  · exact l.1.2.2.1.trans r.1.2.2.1.symm
  · exact funext fun i => (l.1.2.2.2.1 i).trans (r.1.2.2.2.1 i).symm

private theorem SolidaryCreditor_creditors : Exact ⟨.performance,22⟩ := by
  rintro ⟨P,eq,n,face,_⟩ a _ x y l r
  cases x; cases y
  congr 1
  · exact (l.2 () a.history.recipient (.route _) rfl).symm.trans (r.2 () a.history.recipient (.route _) rfl)
  · exact (l.2 () a.history.recipient (.balance _) rfl).symm.trans (r.2 () a.history.recipient (.balance _) rfl)

private theorem Deposit_deposit : Exact ⟨.performance,23⟩ := by
  rintro ⟨P,I,venue,lodged,_⟩ a _ x y l r
  have credit := l.1.2.1.trans r.1.2.1.symm
  have sale := l.1.1.trans r.1.1.symm
  have timely := l.1.2.2.2.1
  rw [credit,sale] at timely
  have iff := timely.trans r.1.2.2.2.1.symm
  cases x; cases y
  congr 1
  · exact boolEq iff
  · exact l.1.2.2.2.2.trans r.1.2.2.2.2.symm

private theorem Conditional_conditional : Exact ⟨.performance,24⟩ := by
  rintro _ a _ x y l r
  exact Prod.ext ((l.2 () () (.status _) rfl).symm.trans (r.2 () () (.status _) rfl)) (l.1.1.trans r.1.1.symm)

private theorem Reciprocal_reciprocal : Exact ⟨.performance,25⟩ := by
  rintro ⟨P,A,_⟩ a _ x y l r
  exact funext fun i => propext ((l.1 i).trans (r.1 i).symm)

private theorem Security_security : Exact ⟨.security,0⟩ := by
  rintro ⟨K,eq,P,J,_⟩ a _ x y l r
  refine Prod.ext ?_ (l.1.1.trans r.1.1.symm)
  have backing : x.1.backing = y.1.backing := funext fun j => (l.2 () j (.backing _) rfl).symm.trans (r.2 () j (.backing _) rfl)
  obtain ⟨_,id₁,debtor₁,creditor₁,balance₁,terms₁,_⟩ := l.1
  obtain ⟨_,id₂,debtor₂,creditor₂,balance₂,terms₂,_⟩ := r.1
  have balance := balance₁.trans balance₂.symm
  have terms : x.1.principal.basis = y.1.principal.basis ∧ x.1.principal.due = y.1.principal.due := by
    cases h : a.history.status <;> rw [h] at terms₁ terms₂ <;>
      exact ⟨terms₁.1.trans terms₂.1.symm,by rw [terms₁.2,balance,← terms₂.2]⟩
  have id := id₁.trans id₂.symm
  have debtor := debtor₁.trans debtor₂.symm
  have creditor := creditor₁.trans creditor₂.symm
  have principal : x.1.principal = y.1.principal := by
    obtain ⟨⟨⟨_,_,_,_,_,_,_⟩,_⟩,_⟩ := x
    obtain ⟨⟨⟨_,_,_,_,_,_,_⟩,_⟩,_⟩ := y
    obtain ⟨basis,due⟩ := terms
    cases id; cases debtor; cases creditor; cases balance; cases basis; cases due; rfl
  change SecurityConsistency.Outcome.mk x.1.principal x.1.backing = y.1
  rw [principal,backing]

private theorem Penalty_penalty : Exact ⟨.security,1⟩ := by
  rintro ⟨K,eq,P,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem Surety_surety : Exact ⟨.security,5⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  cases x; cases y
  congr 1
  · exact propext (l.1.1.trans r.1.1.symm)
  · exact l.1.2.1.trans r.1.2.1.symm
  · exact l.1.2.2.1.trans r.1.2.2.1.symm
  · exact (l.2 () (a.history.hearing.debtorPosition,false) (.amount _) rfl).symm.trans (r.2 () (a.history.hearing.debtorPosition,false) (.amount _) rfl)

private theorem Surety_proceeds : Exact ⟨.security,9⟩ := by
  rintro _ a _ x y l r
  cases x with
  | none => exact (r.2 () () .unavailable l.1).symm
  | some u =>
    obtain ⟨v,eq,one,two⟩ := r.2 () () (.paid _ _) ⟨u,l.1,rfl,rfl⟩
    subst y
    have lu := l.1
    have rv := r.1
    have three := rv.2.2.2.1.trans lu.2.2.2.1.symm
    have left := rv.2.1
    have right := rv.2.2.1
    rw [one] at left
    rw [two] at right
    have senior := Nat.add_left_cancel (left.trans lu.2.1.symm)
    have junior := Nat.add_left_cancel (right.trans lu.2.2.1.symm)
    obtain ⟨_,_,_,⟨_,_⟩⟩ := v
    obtain ⟨_,_,_,⟨_,_⟩⟩ := u
    cases one; cases two; cases three; cases senior; cases junior; rfl

private theorem Surety_repeat : Exact ⟨.security,10⟩ := by
  rintro _ a _ x y l r
  exact (l.2 () () (.allocation _) rfl).symm.trans (r.2 () () (.allocation _) rfl)

private theorem IndependentGuarantee_guarantee : Exact ⟨.security,12⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.trans r.1.2.symm)

private theorem IndependentGuarantee_revision : Exact ⟨.security,14⟩ := by
  rintro ⟨K,P,eq,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.trans r.1.2.symm)

private theorem IndependentGuarantee_Assignment_assignment : Exact ⟨.security,15⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact (l.2 () () (.assessment _) rfl).symm.trans (r.2 () () (.assessment _) rfl)

private theorem GuaranteeRelease_dispatch : Exact ⟨.security,16⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  have read := GuaranteeReleaseConsistency.release_result a.history a.cut.day (by assumption)
  exact (l.2 () () (.recorded _) read).trans (r.2 () () (.recorded _) read).symm

private theorem GuaranteePacket_packet : Exact ⟨.security,17⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact Prod.ext ((l.2 () () (.presentation _) rfl).trans (r.2 () () (.presentation _) rfl).symm)
    ((l.2 () () (.review _) rfl).trans (r.2 () () (.review _) rfl).symm)

private theorem GuaranteeResponse_hold : Exact ⟨.security,20⟩ := by
  rintro ⟨K,P,_⟩ a _ x y l r
  exact (l.2 () () (.recorded _) rfl).trans (r.2 () () (.recorded _) rfl).symm

private theorem GuaranteeTermination_termination : Exact ⟨.security,22⟩ := by
  rintro _ a _ x y l r
  have left := l.2 () () (.computed _ _) ⟨rfl,rfl⟩
  have right := r.2 () () (.computed _ _) ⟨rfl,rfl⟩
  exact Prod.ext (left.1.trans right.1.symm) (left.2.trans right.2.symm)

private theorem GuaranteeCover_cover : Exact ⟨.security,23⟩ := by
  rintro _ a _ x y l r
  have eq := (l.2 () () (.recorded _) rfl).symm.trans (r.2 () () (.recorded _) rfl)
  have left := l.1.2
  rw [eq] at left
  exact Prod.ext eq (Nat.add_left_cancel (left.trans r.1.2.symm))

private theorem Earnest_earnest : Exact ⟨.security,24⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  rename_i valid
  obtain ⟨ordered,parties,purpose,rows,book,sum⟩ := valid
  have run := a.history.file.priceAssessment a.history.issued a.cut rows a.history.paid ordered book sum parties purpose
  exact Prod.ext ((l.2 () () (.recorded _) run).trans (r.2 () () (.recorded _) run).symm)
    ((l.2 () () (.settlement _) ⟨_,run,rfl⟩).trans (r.2 () () (.settlement _) ⟨_,run,rfl⟩).symm)

private theorem SecurityFund_credit : Exact ⟨.security,26⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact (l.2 () () (.posted _) rfl).symm.trans (r.2 () () (.posted _) rfl)

private theorem ClaimTransfer_transfer : Exact ⟨.succession,0⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a _ x y l r
  exact l.1.trans r.1.symm

private theorem AssignmentNotice_notice : Exact ⟨.succession,3⟩ := by
  rintro ⟨K,P,_⟩ a _ x y l r
  exact l.1.trans r.1.symm

private theorem TransferredDefence_defence : Exact ⟨.succession,4⟩ := by
  rintro _ a _ x y l r
  exact (l.2 () () (.answer _) rfl).symm.trans (r.2 () () (.answer _) rfl)

private theorem StatutoryFunding_funding : Exact ⟨.succession,5⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a _ x y l r
  exact (l.2 (0 : Nat) () (.posted _) rfl).symm.trans (r.2 (0 : Nat) () (.posted _) rfl)

private theorem CessionAdmission_cession : Exact ⟨.succession,6⟩ := by
  rintro _ a _ x y l r
  refine Prod.ext (l.1.1.trans r.1.1.symm) ?_
  have eq := l.1.2.trans r.1.2.symm
  cases h : x.2 <;> cases g : y.2 <;> simp [h,g] at eq ⊢

private theorem FutureAssignment_future : Exact ⟨.succession,7⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem CessionRegistration_registration : Exact ⟨.succession,8⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a _ x y l r
  refine Prod.ext (l.1.1.trans r.1.1.symm) ?_
  exact Except.ok.inj ((l.2 [] () (.purchaser _) rfl).symm.trans (r.2 [] () (.purchaser _) rfl))

private theorem AssignmentTurnover_turnover : Exact ⟨.succession,9⟩ := by
  rintro ⟨K,P,eq,eq_1,I,A,face,eq_2,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm)
    (Prod.ext (l.1.2.1.trans r.1.2.1.symm) (l.1.2.2.1.trans r.1.2.2.1.symm))

private theorem AssignmentRisk_risk : Exact ⟨.succession,10⟩ := by
  rintro ⟨K,P,eq,eq_1,I,_⟩ a _ x y l r
  exact Option.some.inj (Except.ok.inj
    ((l.2 () () (.report _) rfl).symm.trans (r.2 () () (.report _) rfl)))

private theorem DebtAssumption_transfer : Exact ⟨.succession,11⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem AssumedDefence_defence : Exact ⟨.succession,12⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.trans r.1.2.symm)

private theorem AssumedAct_act : Exact ⟨.succession,13⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,A,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.1.trans r.1.2.1.symm)

private theorem StatutoryDebt_inheritance : Exact ⟨.succession,14⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,A,_⟩ a _ x y l r
  refine Prod.ext (l.1.1.trans r.1.1.symm) (Prod.ext (l.1.2.1.trans r.1.2.1.symm) ?_)
  funext pay
  exact (l.2 [] ((0 : Nat),(0 : Nat),pay) (.balance _) rfl).symm.trans
    (r.2 [] ((0 : Nat),(0 : Nat),pay) (.balance _) rfl)

private theorem ContractTransfer_contract : Exact ⟨.succession,15⟩ := by
  rintro ⟨K,P,I,eq,eq_1,eq_2,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.trans r.1.2.symm)

private theorem FullDamages_damages : Exact ⟨.liability,0⟩ := by
  rintro ⟨K,P,eq,eq_1,A,_⟩ a _ x y l r
  have eq := l.1.1.trans r.1.1.symm
  have left := l.1.2
  rw [eq] at left
  exact Prod.ext eq (Nat.add_right_cancel (Nat.add_right_cancel (left.trans r.1.2.symm)))

private theorem CoverPrice_cover : Exact ⟨.liability,1⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem OffsetDamages_offset : Exact ⟨.liability,2⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem DefaultInterest_interest : Exact ⟨.liability,3⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem CompensatedPerformance_performance : Exact ⟨.liability,4⟩ := by
  rintro ⟨K,P,eq,eq_1,A,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm)
    (funext fun q => propext ((l.1.2 q).trans (r.1.2 q).symm))

private theorem ReplacementWork_work : Exact ⟨.liability,5⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem IndividualThing_thing : Exact ⟨.liability,6⟩ := by
  rintro ⟨K,P,A,eq,eq_1,eq_2,_⟩ a _ x y l r
  refine Prod.ext (l.1.1.trans r.1.1.symm) (funext ?_)
  intro b
  cases b
  · exact propext ⟨fun h => False.elim (l.1.2.2 h),fun h => False.elim (r.1.2.2 h)⟩
  · exact propext (l.1.2.1.trans r.1.2.1.symm)

private theorem SubsidiaryBalance_subsidiary : Exact ⟨.liability,7⟩ := by
  rintro ⟨K,P,eq,eq_1,A,_⟩ a _ x y l r
  exact l.1.1.trans r.1.1.symm

private theorem LiabilityCap_limit : Exact ⟨.liability,8⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.1.trans r.1.2.1.symm)

private theorem Responsibility_episode : Exact ⟨.liability,9⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.trans r.1.symm

private theorem Performer_actor : Exact ⟨.liability,10⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.trans r.1.symm

private theorem CreditorFault_credit : Exact ⟨.liability,12⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.1.trans r.1.2.1.symm)

private theorem MutualDelay_delay : Exact ⟨.liability,13⟩ := by
  rintro _ a _ x y l r
  exact l.1.trans r.1.symm

private theorem IndemnityAutonomy_indemnity : Exact ⟨.liability,15⟩ := by
  rintro ⟨K,P,eq,eq_1,_⟩ a _ x y l r
  exact l.1.trans r.1.symm

private theorem AccordDischarge_accord : Exact ⟨.termination,0⟩ := by
  rintro _ a _ x y l r
  exact funext fun i => (l.1 i).trans (r.1 i).symm

private theorem PaymentDischarge_settlement : Exact ⟨.termination,1⟩ := by
  rintro _ a _ x y l r
  obtain ⟨u,hu,rfl⟩ := l.1
  obtain ⟨v,hv,rfl⟩ := r.1
  rw [a.history.order.shares_unique _ _ _ _ hu hv]

private theorem SetoffAmount_barred : Exact ⟨.termination,4⟩ := by
  rintro ⟨P,eq,_⟩ a _ x y l r
  exact l.1.trans r.1.symm

private theorem SetoffAmount_assignment : Exact ⟨.termination,5⟩ := by
  rintro ⟨P,_⟩ a _ x y l r
  have eq := l.1.1.trans r.1.1.symm
  have left := l.1.2.1
  rw [eq] at left
  exact Prod.ext eq (Nat.add_left_cancel (left.trans r.1.2.1.symm))

private theorem BondConfusion_bond : Exact ⟨.termination,6⟩ := by
  rintro ⟨P,eq,_⟩ a _ x y l r
  exact Except.ok.inj (l.1.1.symm.trans r.1.1)

private theorem ForgivenessConsent_release : Exact ⟨.termination,8⟩ := by
  rintro _ a _ x y l r
  exact l.1.trans r.1.symm

private theorem AlternativePerformance_alternative : Exact ⟨.termination,9⟩ := by
  rintro ⟨P,eq,_⟩ a _ x y l r
  exact Prod.ext (l.1.1.trans r.1.1.symm) (l.1.2.trans r.1.2.symm)

private theorem PersonalLiquidation_joint_termination : Exact ⟨.termination,11⟩ := by
  rintro _ a _ x y l r
  exact l.1.trans r.1.symm

def proof : (p : Paragraph) → Option (PLift (Exact p))
  | ⟨.notion,⟨0,_⟩⟩ => some ⟨PersonalDefence_personalDefence⟩
  | ⟨.notion,⟨1,_⟩⟩ => some ⟨PartialPerformance_partialOffer⟩
  | ⟨.notion,⟨2,_⟩⟩ => some ⟨PersonalDefence_personalDefence⟩
  | ⟨.notion,⟨3,_⟩⟩ => some ⟨Choice_alternative⟩
  | ⟨.notion,⟨4,_⟩⟩ => some ⟨Choice_facultative⟩
  | ⟨.notion,⟨5,_⟩⟩ => some ⟨InKind_court⟩
  | ⟨.performance,⟨0,_⟩⟩ => some ⟨ProperPerformance_performance⟩
  | ⟨.performance,⟨1,_⟩⟩ => some ⟨Intercreditor_allocation⟩
  | ⟨.performance,⟨2,_⟩⟩ => some ⟨PerformanceCost_transfer⟩
  | ⟨.performance,⟨3,_⟩⟩ => some ⟨Unilateral_exercise⟩
  | ⟨.performance,⟨4,_⟩⟩ => some ⟨PartialPerformance_partialOffer⟩
  | ⟨.performance,⟨5,_⟩⟩ => some ⟨Recipient_recipient⟩
  | ⟨.performance,⟨6,_⟩⟩ => some ⟨ThirdParty_payment⟩
  | ⟨.performance,⟨7,_⟩⟩ => some ⟨DatedPayment_datedPayment⟩
  | ⟨.performance,⟨8,_⟩⟩ => some ⟨EarlyPerformance_early⟩
  | ⟨.performance,⟨9,_⟩⟩ => some ⟨Wire_bank⟩
  | ⟨.performance,⟨10,_⟩⟩ => some ⟨Currency_currency⟩
  | ⟨.performance,⟨11,_⟩⟩ => some ⟨UseInterest_period⟩
  | ⟨.performance,⟨12,_⟩⟩ => some ⟨Maintenance_maintenance⟩
  | ⟨.performance,⟨13,_⟩⟩ => some ⟨PerformanceCost_transfer⟩
  | ⟨.performance,⟨14,_⟩⟩ => some ⟨Payment_distribution⟩
  | ⟨.performance,⟨15,_⟩⟩ => some ⟨Choice_alternative⟩
  | ⟨.performance,⟨16,_⟩⟩ => some ⟨Choice_facultative⟩
  | ⟨.performance,⟨17,_⟩⟩ => some ⟨Plural_several⟩
  | ⟨.performance,⟨18,_⟩⟩ => some ⟨Plural_solidary⟩
  | ⟨.performance,⟨19,_⟩⟩ => some ⟨Plural_solidary⟩
  | ⟨.performance,⟨20,_⟩⟩ => some ⟨Plural_solidary⟩
  | ⟨.performance,⟨21,_⟩⟩ => some ⟨Recourse_recourse⟩
  | ⟨.performance,⟨22,_⟩⟩ => some ⟨SolidaryCreditor_creditors⟩
  | ⟨.performance,⟨23,_⟩⟩ => some ⟨Deposit_deposit⟩
  | ⟨.performance,⟨24,_⟩⟩ => some ⟨Conditional_conditional⟩
  | ⟨.performance,⟨25,_⟩⟩ => some ⟨Reciprocal_reciprocal⟩
  | ⟨.security,⟨0,_⟩⟩ => some ⟨Security_security⟩
  | ⟨.security,⟨1,_⟩⟩ => some ⟨Penalty_penalty⟩
  | ⟨.security,⟨2,_⟩⟩ => some ⟨Penalty_penalty⟩
  | ⟨.security,⟨3,_⟩⟩ => some ⟨Penalty_penalty⟩
  | ⟨.security,⟨5,_⟩⟩ => some ⟨Surety_surety⟩
  | ⟨.security,⟨6,_⟩⟩ => some ⟨Surety_surety⟩
  | ⟨.security,⟨7,_⟩⟩ => some ⟨Surety_surety⟩
  | ⟨.security,⟨8,_⟩⟩ => some ⟨Surety_surety⟩
  | ⟨.security,⟨9,_⟩⟩ => some ⟨Surety_proceeds⟩
  | ⟨.security,⟨10,_⟩⟩ => some ⟨Surety_repeat⟩
  | ⟨.security,⟨12,_⟩⟩ => some ⟨IndependentGuarantee_guarantee⟩
  | ⟨.security,⟨13,_⟩⟩ => some ⟨IndependentGuarantee_guarantee⟩
  | ⟨.security,⟨14,_⟩⟩ => some ⟨IndependentGuarantee_revision⟩
  | ⟨.security,⟨15,_⟩⟩ => some ⟨IndependentGuarantee_Assignment_assignment⟩
  | ⟨.security,⟨16,_⟩⟩ => some ⟨GuaranteeRelease_dispatch⟩
  | ⟨.security,⟨17,_⟩⟩ => some ⟨GuaranteePacket_packet⟩
  | ⟨.security,⟨18,_⟩⟩ => some ⟨GuaranteePacket_packet⟩
  | ⟨.security,⟨20,_⟩⟩ => some ⟨GuaranteeResponse_hold⟩
  | ⟨.security,⟨22,_⟩⟩ => some ⟨GuaranteeTermination_termination⟩
  | ⟨.security,⟨23,_⟩⟩ => some ⟨GuaranteeCover_cover⟩
  | ⟨.security,⟨24,_⟩⟩ => some ⟨Earnest_earnest⟩
  | ⟨.security,⟨25,_⟩⟩ => some ⟨Earnest_earnest⟩
  | ⟨.security,⟨26,_⟩⟩ => some ⟨SecurityFund_credit⟩
  | ⟨.security,⟨27,_⟩⟩ => some ⟨SecurityFund_credit⟩
  | ⟨.succession,⟨0,_⟩⟩ => some ⟨ClaimTransfer_transfer⟩
  | ⟨.succession,⟨1,_⟩⟩ => some ⟨ClaimTransfer_transfer⟩
  | ⟨.succession,⟨2,_⟩⟩ => some ⟨ClaimTransfer_transfer⟩
  | ⟨.succession,⟨3,_⟩⟩ => some ⟨AssignmentNotice_notice⟩
  | ⟨.succession,⟨4,_⟩⟩ => some ⟨TransferredDefence_defence⟩
  | ⟨.succession,⟨5,_⟩⟩ => some ⟨StatutoryFunding_funding⟩
  | ⟨.succession,⟨6,_⟩⟩ => some ⟨CessionAdmission_cession⟩
  | ⟨.succession,⟨7,_⟩⟩ => some ⟨FutureAssignment_future⟩
  | ⟨.succession,⟨8,_⟩⟩ => some ⟨CessionRegistration_registration⟩
  | ⟨.succession,⟨9,_⟩⟩ => some ⟨AssignmentTurnover_turnover⟩
  | ⟨.succession,⟨10,_⟩⟩ => some ⟨AssignmentRisk_risk⟩
  | ⟨.succession,⟨11,_⟩⟩ => some ⟨DebtAssumption_transfer⟩
  | ⟨.succession,⟨12,_⟩⟩ => some ⟨AssumedDefence_defence⟩
  | ⟨.succession,⟨13,_⟩⟩ => some ⟨AssumedAct_act⟩
  | ⟨.succession,⟨14,_⟩⟩ => some ⟨StatutoryDebt_inheritance⟩
  | ⟨.succession,⟨15,_⟩⟩ => some ⟨ContractTransfer_contract⟩
  | ⟨.liability,⟨0,_⟩⟩ => some ⟨FullDamages_damages⟩
  | ⟨.liability,⟨1,_⟩⟩ => some ⟨CoverPrice_cover⟩
  | ⟨.liability,⟨2,_⟩⟩ => some ⟨OffsetDamages_offset⟩
  | ⟨.liability,⟨3,_⟩⟩ => some ⟨DefaultInterest_interest⟩
  | ⟨.liability,⟨4,_⟩⟩ => some ⟨CompensatedPerformance_performance⟩
  | ⟨.liability,⟨5,_⟩⟩ => some ⟨ReplacementWork_work⟩
  | ⟨.liability,⟨6,_⟩⟩ => some ⟨IndividualThing_thing⟩
  | ⟨.liability,⟨7,_⟩⟩ => some ⟨SubsidiaryBalance_subsidiary⟩
  | ⟨.liability,⟨8,_⟩⟩ => some ⟨LiabilityCap_limit⟩
  | ⟨.liability,⟨9,_⟩⟩ => some ⟨Responsibility_episode⟩
  | ⟨.liability,⟨10,_⟩⟩ => some ⟨Performer_actor⟩
  | ⟨.liability,⟨11,_⟩⟩ => some ⟨Performer_actor⟩
  | ⟨.liability,⟨12,_⟩⟩ => some ⟨CreditorFault_credit⟩
  | ⟨.liability,⟨13,_⟩⟩ => some ⟨MutualDelay_delay⟩
  | ⟨.liability,⟨14,_⟩⟩ => some ⟨MutualDelay_delay⟩
  | ⟨.liability,⟨15,_⟩⟩ => some ⟨IndemnityAutonomy_indemnity⟩
  | ⟨.termination,⟨0,_⟩⟩ => some ⟨AccordDischarge_accord⟩
  | ⟨.termination,⟨1,_⟩⟩ => some ⟨PaymentDischarge_settlement⟩
  | ⟨.termination,⟨2,_⟩⟩ => some ⟨AccordDischarge_accord⟩
  | ⟨.termination,⟨4,_⟩⟩ => some ⟨SetoffAmount_barred⟩
  | ⟨.termination,⟨5,_⟩⟩ => some ⟨SetoffAmount_assignment⟩
  | ⟨.termination,⟨6,_⟩⟩ => some ⟨BondConfusion_bond⟩
  | ⟨.termination,⟨8,_⟩⟩ => some ⟨ForgivenessConsent_release⟩
  | ⟨.termination,⟨9,_⟩⟩ => some ⟨AlternativePerformance_alternative⟩
  | ⟨.termination,⟨10,_⟩⟩ => some ⟨AlternativePerformance_alternative⟩
  | ⟨.termination,⟨11,_⟩⟩ => some ⟨PersonalLiquidation_joint_termination⟩
  | ⟨.termination,⟨12,_⟩⟩ => some ⟨PersonalLiquidation_joint_termination⟩
  | _ => none

def covered := ParagraphReview.paragraphs.filter fun p => (proof p).isSome
example : covered.length = 99 := rfl

theorem covered_exact (p : Paragraph) (mem : p ∈ covered) : Exact p := by
  have yes := (List.mem_filter.mp mem).2
  cases h : proof p with
  | none => simp [h] at yes
  | some cert => exact cert.down

theorem unique_outcome (p : Paragraph) (mem : p ∈ covered)
    (args : (entry p).schema.Parameters) (a)
    (valid : (instanceAt p args).model.admissible a) :
    ∃ x, Composition.Witness (instanceAt p args).model a x ∧
      ∀ y, Composition.Witness (instanceAt p args).model a y → y = x := by
  obtain ⟨x,w⟩ := (instanceAt p args).registered.realizable (entry p).proved a valid
  exact ⟨x,w,fun y h => covered_exact p mem args a valid y x h w⟩

end Obligations.Audit.Determined
