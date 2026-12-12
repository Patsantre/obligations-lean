import Audit.ParagraphReview

namespace Obligations.Audit.DesignatedTransferParagraphs
open Consistency PaymentAllocation PaymentComponents PaymentDischargeConsistency

/-- Первый договор — тот, на который своевременно назначен платёж. -/
structure History extends PerformanceCostConsistency.History where
  otherDebt : Nat

def payment (h : History) : PaymentConsistency.History :=
  ⟨⟨h.debt.total,h.otherDebt⟩,h.transfer.receivedBySeller,.only .first⟩

structure Outcome where
  shares : Amounts
  accounts : Account → Nat
  transfer : PerformanceCostConsistency.Outcome

inductive Topic where | expenses | components | designation | discharge

def paragraph : Topic → Paragraphs.Paragraph
  | .expenses => ⟨.performance,2⟩
  | .components => ⟨.performance,13⟩
  | .designation => ⟨.performance,14⟩
  | .discharge => ⟨.termination,1⟩

def paymentProjection : Projection History Unit PaymentConsistency.History Unit := ⟨payment,id⟩
def transferProjection : Projection History Unit PerformanceCostConsistency.History Unit :=
  ⟨History.toHistory,id⟩

private def costs : Family.Part History Unit Outcome :=
  Family.part PerformanceCostConsistency.transferModel transferProjection Outcome.transfer

def part : Topic → Family.Part History Unit Outcome
  | .expenses | .components => costs
  | .designation => Family.part PaymentConsistency.distribution
      ⟨fun h => forDistribution.facts (payment h),id⟩ Outcome.shares
  | .discharge => Family.part settlement paymentProjection Outcome.accounts

theorem registered (i : Topic) :
    Paragraphs.Specializes (part i).localModel (Paragraphs.entry (paragraph i)).statement := by
  cases i <;> exact .direct

def valid (a : Assessment History Unit) :=
  PerformanceCostConsistency.transferModel.admissible (transferProjection a)

def agrees (a : Assessment History Unit) (o : Outcome) :=
  reconciled (paymentProjection a) o.shares o.accounts ∧
  o.accounts (.debt .first) = o.transfer.result.remaining.total ∧
  o.accounts (.debt .second) = a.history.otherDebt ∧
  o.accounts .unapplied = o.transfer.result.unapplied ∧
  o.transfer.debit = o.shares.total + o.accounts .unapplied + o.transfer.fee

def model := Family.model part valid agrees

private theorem payment_valid (a : Assessment History Unit) (h : valid a) :
    settlement.admissible (paymentProjection a) := by
  refine ⟨h.1,?_,?_⟩
  · change min _ a.history.debt.total ≤ a.history.debt.total + a.history.otherDebt
    omega
  · exact Nat.min_le_right _ _

theorem jointly_realizable : JointlyRealizable model := by
  intro a h
  let pa := paymentProjection a
  obtain ⟨⟨s,out⟩,pair,link⟩ := combined_covers_payment pa (payment_valid a h)
  obtain ⟨allocated,discharged,_⟩ := (Composition.witness_iff ..).mp pair
  have source := (registered .expenses).realizable (Paragraphs.entry (paragraph .expenses)).proved
  obtain ⟨t,cost⟩ := source (transferProjection a) h
  have cash := link.2
  have one := link.1 Side.first
  have two := link.1 Side.second
  have posted := allocated.1
  have noneSecond : s.second = 0 := posted.2.2.2
  have used : s.total = min a.history.transfer.receivedBySeller a.history.debt.total := posted.2.2.1
  have fees := cost.1.2.1
  have conserved := cost.1.2.2.1
  have excess := cost.1.2.2.2.2.1
  change out .unapplied + s.total = a.history.transfer.receivedBySeller at cash
  change out (.debt .first) + s.first = a.history.debt.total at one
  change out (.debt .second) + s.second = a.history.otherDebt at two
  change t.debit = a.history.transfer.receivedBySeller + t.fee at fees
  change t.result.remaining.total + t.debit = a.history.debt.total + t.result.unapplied + t.fee at conserved
  change t.result.unapplied = a.history.transfer.receivedBySeller - a.history.debt.total at excess
  refine ⟨⟨s,out,t⟩,(Family.witness_iff ..).mpr ⟨?_,?_⟩⟩
  · change reconciled pa s out ∧ _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
    simp only [Amounts.total] at used cash
    refine ⟨link,?_,?_,?_,?_⟩ <;> dsimp only [Amounts.total] <;> omega
  · intro i _
    cases i with
    | expenses | components => exact cost
    | designation => exact allocated
    | discharge => exact discharged

/-- Ведомость одного перевода, включая внешнюю комиссию банка. -/
def statement (h : History) : Outcome :=
  let paid := h.transfer.receivedBySeller
  let used := min paid h.debt.total
  let accounts : Account → Nat
    | .debt .first => h.debt.total - used
    | .debt .second => h.otherDebt
    | .unapplied => paid - used
  ⟨⟨used,0⟩,accounts,⟨h.transfer.debited,h.transfer.senderBankFee,h.debt.settle paid h.order⟩⟩

private theorem costs_exact (a : Assessment PerformanceCostConsistency.History Unit)
    (t : PerformanceCostConsistency.Outcome)
    (w : Composition.Witness PerformanceCostConsistency.transferModel a t) :
    t = ⟨a.history.transfer.debited,a.history.transfer.senderBankFee,
      a.history.debt.settle a.history.transfer.receivedBySeller a.history.order⟩ := by
  let s := a.history.debt.settle a.history.transfer.receivedBySeller a.history.order
  have reported (c : OrdinaryPart) : s.remaining.amount c = t.result.remaining.amount c :=
    w.2 () (.remaining c) _ rfl
  have fee := w.2 () .fee _ rfl
  have debit := w.2 () .debit _ rfl
  have surplus : s.unapplied = t.result.unapplied := w.2 () .surplus _ rfl
  have delay : s.remaining.delayInterest = t.result.remaining.delayInterest := w.2 () .delayInterest _ rfl
  have x := reported .costs
  have y := reported .useInterest
  have z := reported .principal
  change t = ⟨_,_,s⟩
  cases t with
  | mk d f result =>
    obtain ⟨⟨c,u,p,i⟩,v⟩ := result
    generalize he : s = out at *
    obtain ⟨⟨c',u',p',i'⟩,v'⟩ := out
    simp_all [Debt.amount,PerformanceCostConsistency.transferModel]

theorem outcome_exact (a : Assessment History Unit) (h : valid a) (o : Outcome) :
    Composition.Witness model a o ↔ o = statement a.history := by
  have forced (x : Outcome) (w : Composition.Witness model a x) : x = statement a.history := by
    obtain ⟨agree,all⟩ := (Family.witness_iff ..).mp w
    have allocated := (all .designation trivial).1
    have used : x.shares.total = min a.history.transfer.receivedBySeller a.history.debt.total := allocated.2.2.1
    have second : x.shares.second = 0 := allocated.2.2.2
    have cost := costs_exact (transferProjection a) x.transfer (all .expenses trivial)
    have one := agree.1.1 Side.first
    have cash := agree.1.2
    change x.accounts (.debt .first) + x.shares.first = a.history.debt.total at one
    change x.accounts .unapplied + x.shares.total = a.history.transfer.receivedBySeller at cash
    have accounts : x.accounts = (statement a.history).accounts := by
      funext k
      cases k with
      | debt side =>
        cases side with
        | first => simp only [statement]; simp only [Amounts.total] at used; omega
        | second => exact agree.2.2.1
      | unapplied => simp only [statement]; omega
    obtain ⟨⟨f,s⟩,out,t⟩ := x
    simp only [Amounts.total] at used
    dsimp only at second used cost accounts
    subst s
    simp only [Nat.add_zero] at used
    subst f
    cases accounts
    rw [cost]
    rfl
  constructor
  · exact forced o
  · rintro rfl
    obtain ⟨x,w⟩ := jointly_realizable a h
    exact forced x w ▸ w

private def topicFor : Paragraphs.Paragraph → Option Topic
  | ⟨.performance,⟨2,_⟩⟩ => some .expenses
  | ⟨.performance,⟨13,_⟩⟩ => some .components
  | ⟨.performance,⟨14,_⟩⟩ => some .designation
  | ⟨.termination,⟨1,_⟩⟩ => some .discharge
  | _ => none

private instance (x y : PerformanceCostConsistency.Outcome) : Decidable (x = y) :=
  by cases x; cases y; simp only [PerformanceCostConsistency.Outcome.mk.injEq]; infer_instance

private instance (f g : Account → Nat) : Decidable (f = g) :=
  decidable_of_iff (f (.debt .first) = g (.debt .first) ∧ f (.debt .second) = g (.debt .second) ∧
    f .unapplied = g .unapplied) (by
      constructor
      · rintro ⟨one,two,rest⟩
        funext k
        cases k with
        | debt side => cases side <;> assumption
        | unapplied => exact rest
      · rintro rfl; exact ⟨rfl,rfl,rfl⟩)

instance statementDecidableEq : DecidableEq Outcome := fun x y => by
  cases x; cases y; simp only [Outcome.mk.injEq]; infer_instance

private def agreesOnTopic (i : Topic) (x y : Outcome) : Bool :=
  match i with
  | .expenses | .components => decide (x.transfer = y.transfer)
  | .designation => decide (x.shares = y.shares)
  | .discharge => decide (x.accounts = y.accounts)

def review (h : History) (o : Outcome) (p : Paragraphs.Paragraph) : Option Bool :=
  (topicFor p).map (fun i => agreesOnTopic i o (statement h))

private theorem agreesOnTopic_eq (i : Topic) (x y : Outcome) :
    agreesOnTopic i x y = true ↔ (part i).outcome x = (part i).outcome y := by
  cases i <;> simp [agreesOnTopic,part,costs,Family.part]

theorem review_exact (a : Assessment History Unit) (h : valid a) (o : Outcome) (i : Topic) :
    review a.history o (paragraph i) = some true ↔
      Composition.Witness (part i).localModel ((part i).inputs a) ((part i).outcome o) := by
  have lookup : topicFor (paragraph i) = some i := by cases i <;> rfl
  simp only [review,lookup,Option.map,Option.some.injEq,agreesOnTopic_eq]
  have base := ((Family.witness_iff ..).mp ((outcome_exact a h _).mpr rfl)).2
  constructor
  · intro eq
    rw [eq]
    exact base i (by cases i <;> trivial)
  · intro w
    have canonical := base i (by cases i <;> trivial)
    cases i with
    | expenses | components => exact costs_exact _ _ w
    | designation =>
      exact (payment a.history).order.shares_unique _ _ _ _ w.1 canonical.1
    | discharge =>
      obtain ⟨s,hs,eq⟩ := w.1
      obtain ⟨t,ht,eq'⟩ := canonical.1
      cases (payment a.history).order.shares_unique _ _ _ _ hs ht
      exact eq.trans eq'.symm

/-- На допустимом срезе прохождение всех четырёх проверок уже обеспечивает
согласование сумм между моделями и существование общего исхода с этими полями. -/
theorem review_joint (a : Assessment History Unit) (h : valid a) (o : Outcome) :
    (∀ i, review a.history o (paragraph i) = some true) ↔ Composition.Witness model a o := by
  constructor
  · intro ok
    have field (i : Topic) : (part i).outcome o = (part i).outcome (statement a.history) := by
      apply (agreesOnTopic_eq ..).mp
      have m := ok i
      cases i <;> exact Option.some.inj m
    have shares := field .designation
    have accounts := field .discharge
    have transfer := field .expenses
    apply (outcome_exact a h o).mpr
    exact (by cases o; congr 1 <;> assumption : o = ⟨(statement a.history).shares,(statement a.history).accounts,(statement a.history).transfer⟩)
  · intro w i
    exact (review_exact a h o i).mpr (((Family.witness_iff ..).mp w).2 i (by cases i <;> trivial))

theorem remaining_iff_statement (a : Assessment History Unit) (h : valid a)
    (xs : List Outcome) (o : Outcome) :
    o ∈ ParagraphReview.remaining xs (review a.history) ↔ o ∈ xs ∧ o = statement a.history := by
  rw [ParagraphReview.remaining_exact,← outcome_exact a h o,← review_joint a h o]
  constructor
  · rintro ⟨mem,all⟩
    refine ⟨mem,fun i => ?_⟩
    have lookup : topicFor (paragraph i) = some i := by cases i <;> rfl
    have ok := all (paragraph i)
    simp only [review,lookup,Option.map] at ok ⊢
    cases test : agreesOnTopic i o (statement a.history) <;> simp_all
  · rintro ⟨mem,all⟩
    refine ⟨mem,fun p => ?_⟩
    unfold review
    cases eq : topicFor p with
    | none => simp
    | some i =>
      have lookup : topicFor (paragraph i) = some i := by cases i <;> rfl
      have ok := all i
      simp only [review,lookup,Option.map,Option.some.injEq] at ok
      simp [ok]

private def sample (cash : Nat) : Assessment History Unit :=
  ⟨{debt := ⟨5,10,85,0⟩,transfer := ⟨cash,3⟩,order := statutory,
    received := ⟨8,0⟩,otherDebt := 90},⟨8,0⟩,⟨8,0⟩,()⟩

example : let a := sample 12
    Composition.Witness model a (statement a.history) ∧
    (statement a.history).transfer.result.remaining = ⟨0,3,85,0⟩ ∧
    (statement a.history).accounts (.debt .second) = 90 ∧
    (statement a.history).transfer.debit = 15 := by
  exact ⟨(outcome_exact (sample 12) ⟨rfl,rfl⟩ _).mpr rfl,rfl,rfl,rfl⟩

example : let a := sample 120
    Composition.Witness model a (statement a.history) ∧
    (statement a.history).accounts (.debt .first) = 0 ∧
    (statement a.history).accounts (.debt .second) = 90 ∧
    (statement a.history).accounts .unapplied = 20 ∧
    (statement a.history).transfer.debit = 123 := by
  exact ⟨(outcome_exact (sample 120) ⟨rfl,rfl⟩ _).mpr rfl,rfl,rfl,rfl,rfl⟩

private def wrongDebt (h : History) : Outcome :=
  let x := statement h
  {x with shares := ⟨0,x.shares.first⟩}

private def spentSurplus (h : History) : Outcome :=
  let x := statement h
  {x with accounts := fun k => match k with
    | .unapplied => 0
    | .debt side => x.accounts (.debt side)}

private def extraFee (h : History) : Outcome :=
  let x := statement h
  {x with transfer := {x.transfer with fee := x.transfer.fee+1}}

private def rejected (h : History) (o : Outcome) :=
  (ParagraphReview.paragraphs.filter (fun p => review h o p == some false)).map
    (fun p => (reprChapter p.1,p.2.val+1))
where
  reprChapter : Paragraphs.Chapter → Nat
    | .notion => 1 | .performance => 2 | .security => 3
    | .succession => 4 | .liability => 5 | .termination => 6

#guard rejected (sample 120).history (wrongDebt (sample 120).history) == [(2,15)]
#guard rejected (sample 120).history (spentSurplus (sample 120).history) == [(6,2)]
#guard rejected (sample 120).history (extraFee (sample 120).history) == [(2,3),(2,14)]
#guard (ParagraphReview.unresolved (review (sample 120).history) (statement (sample 120).history)).length == 101

end Obligations.Audit.DesignatedTransferParagraphs
