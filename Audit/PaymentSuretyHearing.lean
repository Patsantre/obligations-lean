import Audit.PaymentSuretyBook
import Audit.SuretyConsistency

namespace Obligations.Audit.PaymentSuretyHearing
open Consistency Security Surety PaymentSuretyHistory PaymentSuretyBook

/-- На рассмотрение передаётся тот же заём с теми же зачислениями, что
и в платёжной ведомости. Дата и момент осведомлённости сохраняются. -/
def hearingCase [DecidableEq K] [DecidableEq P] (a : Assessment (History K P) Unit)
    (book : Outcome) (hearing : Hearing K P) : Assessment (SuretyConsistency.History K P) Unit :=
  let f := withPostings a.history.file a.history.other (book.entries.map PaymentSuretyReplay.Entry.toPosting)
  let d := loanDebt f.loan f.status f.calendar a.cut.day f.journal {} a.history.demand
  ⟨⟨f.terms,[d],f.journal,none,hearing⟩,a.cut,a.knownThrough,()⟩

/-- Судебная оценка даёт доступную сумму с учётом возражений.
Ограничение обеспеченной частью применяется к той же оценке, в том числе
когда одна из процедур возвращает ошибку. -/
def agreedCollection (assessment : Except Issue Nat) (parts : Except EndIssue PrincipalParts) :
    Except EndIssue Nat := do
  let available ← assessment.mapError EndIssue.terms
  return min available (← parts).secured

theorem witnesses_agree [DecidableEq K] [DecidableEq P] (a : Assessment (History K P) Unit)
    (hearing : Hearing K P) (same : a.history.hearing = some hearing)
    (book : Outcome) (court : SuretyConsistency.Outcome P)
    (b : Composition.Witness (model K P) a book)
    (w : Composition.Witness SuretyConsistency.model (hearingCase a book hearing) court) :
    book.collection = agreedCollection court.result book.parts ∧
      court.surety = a.history.file.terms.surety ∧ court.creditor = a.history.file.terms.creditor := by
  let f := withPostings a.history.file a.history.other (book.entries.map PaymentSuretyReplay.Entry.toPosting)
  let d := loanDebt f.loan f.status f.calendar a.cut.day f.journal {} a.history.demand
  let raw := f.terms.amount a.cut.day [d] f.journal none (some hearing)
  have read : raw = court.result := w.2 () (hearing.debtorPosition,hearing.contractualBan) (.amount raw) rfl
  obtain ⟨_,_,_,parts,col⟩ := b.1
  constructor
  · rw [col,parts,← read,same]
    rfl
  · have parties : f.terms.surety = court.surety ∧ f.terms.creditor = court.creditor :=
      ⟨w.1.2.1.symm,w.1.2.2.1.symm⟩
    have unchanged (es : List Posting) (base : RecoveryFile K P) :
        (withPostings base a.history.other es).terms = base.terms := by
      induction es generalizing base with
      | nil => rfl
      | cons _ _ ih => exact ih _
    have eq := unchanged (book.entries.map PaymentSuretyReplay.Entry.toPosting) a.history.file
    change f.terms = a.history.file.terms at eq
    exact ⟨parties.1.symm.trans (congrArg Terms.surety eq),parties.2.symm.trans (congrArg Terms.creditor eq)⟩

theorem hearing_joint_result [DecidableEq K] [DecidableEq P] (a : Assessment (History K P) Unit)
    (valid : (model K P).admissible a) (hearing : Hearing K P) (same : a.history.hearing = some hearing) :
    ∃ book court, Composition.Witness (model K P) a book ∧
      Composition.Witness SuretyConsistency.model (hearingCase a book hearing) court ∧
      book.collection = agreedCollection court.result book.parts ∧
      court.surety = a.history.file.terms.surety ∧ court.creditor = a.history.file.terms.creditor := by
  obtain ⟨book,b⟩ := book_realizable a valid
  obtain ⟨court,w⟩ := SuretyConsistency.surety_realizable (hearingCase a book hearing) valid.1
  exact ⟨book,court,b,w,witnesses_agree a hearing same book court b w⟩

/-- Волеизъявление должника и договорный запрет возражений варьируются
при одних фактах, долгах и заявленных поручителем возражениях. Все версии
имеют одну платёжную ведомость и одну судебную оценку. -/
theorem all_stances_joint [DecidableEq K] [DecidableEq P] (a : Assessment (History K P) Unit)
    (valid : (model K P).admissible a) (hearing : Hearing K P) (same : a.history.hearing = some hearing) :
    ∃ book court, Composition.Witness (model K P) a book ∧
      Composition.Witness SuretyConsistency.model (hearingCase a book hearing) court ∧
      book.collection = agreedCollection court.result book.parts ∧
      ∀ stance ban, let revised := {hearing with debtorPosition := stance, contractualBan := ban}
        let b := {a with history := {a.history with hearing := some revised}}
        Composition.Witness (model K P) b book ∧
          Composition.Witness SuretyConsistency.model (hearingCase b book revised) court := by
  obtain ⟨book,court,b,w,col,_⟩ := hearing_joint_result a valid hearing same
  refine ⟨book,court,b,w,col,?_⟩
  intro stance ban revised changed
  let f := withPostings a.history.file a.history.other (book.entries.map PaymentSuretyReplay.Entry.toPosting)
  let d := loanDebt f.loan f.status f.calendar a.cut.day f.journal {} a.history.demand
  have invariant : f.terms.amount a.cut.day [d] f.journal none (some revised) =
      f.terms.amount a.cut.day [d] f.journal none (some hearing) :=
    debtorCannotRemoveDefence _ _ _ _ _ _ _ _
  have collection : f.collectiblePrincipal a.cut.day a.history.demand (some revised) .securedFirstByAgreement =
      f.collectiblePrincipal a.cut.day a.history.demand a.history.hearing .securedFirstByAgreement := by
    rw [same]
    unfold RecoveryFile.collectiblePrincipal
    dsimp only
    rw [show f.terms.amount a.cut.day [loanDebt f.loan f.status f.calendar a.cut.day f.journal {} a.history.demand]
      f.journal none (some revised) = _ from invariant]
  obtain ⟨tx,cash,due,parts,recover⟩ := b.1
  have poss : (model K P).possible changed book := ⟨tx,cash,due,parts,recover.trans collection.symm⟩
  obtain ⟨other,wo⟩ := book_realizable changed valid
  cases possible_unique wo.1 poss
  exact ⟨wo,w.1,fun n st finding rule => w.2 n st finding rule⟩

/-- Для всей истории достаточно допустимости последнего среза. Из одного
журнала получаются ведомости всех прежних дней и совместимые с ними
судебные оценки при тех же заданных обстоятельствах рассмотрения. -/
theorem hearings_through_history [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (valid : (model K P).admissible a)
    (hearing : Hearing K P) (same : a.history.hearing = some hearing) :
    ∃ finalBook, Composition.Witness (model K P) a finalBook ∧
      ∀ cut known : Moment, cut.day ≤ a.cut.day → known.before cut = false →
        let early := {a with cut := cut, knownThrough := known}
        let book := bookThrough a.history finalBook cut.day
        Composition.Witness (model K P) early book ∧
          ∃ court, Composition.Witness SuretyConsistency.model (hearingCase early book hearing) court ∧
            book.collection = agreedCollection court.result book.parts ∧
            court.surety = a.history.file.terms.surety ∧ court.creditor = a.history.file.terms.creditor := by
  obtain ⟨finalBook,finalWitness,days⟩ := history_books_joint a valid
  refine ⟨finalBook,finalWitness,?_⟩
  intro cut known ordered clock early book
  obtain ⟨w,_⟩ := days cut known ordered clock
  obtain ⟨court,judged⟩ := SuretyConsistency.surety_realizable (hearingCase early book hearing) clock
  exact ⟨w,court,judged,witnesses_agree early hearing same book court w judged⟩

/-- Факты рассмотрения указаны для каждого момента. Проводки по-прежнему
относятся к дням. Все версии ведомости используют одну платёжную историю. -/
def hearingAt (a : Assessment (History K P) Unit) (cut known : Moment)
    (facts : Moment → Option (Hearing K P)) : Assessment (History K P) Unit :=
  {a with history := {a.history with hearing := facts cut}, cut := cut, knownThrough := known}

theorem hearings_change_through_history [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (valid : (model K P).admissible a) :
    ∃ finalBook, Composition.Witness (model K P) a finalBook ∧
      ∀ (facts : Moment → Option (Hearing K P)) (cut known : Moment),
        cut.day ≤ a.cut.day → known.before cut = false →
        let b := hearingAt a cut known facts
        let book := bookThrough b.history finalBook cut.day
        let base := bookThrough a.history finalBook cut.day
        Composition.Witness (model K P) b book ∧
          (∀ other, Composition.Witness (model K P) b other → other = book) ∧
          book.entries = base.entries ∧ book.cash = base.cash ∧ book.due = base.due ∧ book.parts = base.parts ∧
          ∀ h, facts cut = some h →
            ∃ court, Composition.Witness SuretyConsistency.model (hearingCase b book h) court ∧
              book.collection = agreedCollection court.result book.parts ∧
              court.surety = a.history.file.terms.surety ∧ court.creditor = a.history.file.terms.creditor := by
  obtain ⟨finalBook,fw,days⟩ := history_books_joint a valid
  refine ⟨finalBook,fw,?_⟩
  intro facts cut known ordered clock b book base
  obtain ⟨orig,_⟩ := days cut known ordered clock
  have tr := orig.1.1
  have ok : (model K P).admissible b :=
    ⟨clock,valid.2.1,(PaymentSuretyReplay.admissible_iff_trace ..).mpr ⟨_,tr⟩⟩
  have possible : (model K P).possible b book := ⟨tr,rfl,rfl,rfl,rfl⟩
  obtain ⟨other,w⟩ := book_realizable b ok
  cases possible_unique w.1 possible
  refine ⟨w,fun _ v => possible_unique v.1 w.1,rfl,rfl,rfl,rfl,?_⟩
  intro h read
  obtain ⟨court,judged⟩ := SuretyConsistency.surety_realizable (hearingCase b book h) clock
  exact ⟨court,judged,witnesses_agree b h read book court w judged⟩

/-- Последовательность полных состояний рассмотрения дела в порядке
регистрации. При одинаковой отметке применяется последняя запись. -/
def recordedHearing (initial : Option (Hearing K P))
    (events : List (Moment × Option (Hearing K P))) (cut : Moment) : Option (Hearing K P) :=
  events.foldl (fun old event => if cut.before event.1 then old else event.2) initial

theorem future_hearings_preserve (initial : Option (Hearing K P))
    (past future : List (Moment × Option (Hearing K P))) (cut : Moment)
    (later : ∀ event ∈ future, cut.before event.1 = true) :
    recordedHearing initial (past ++ future) cut = recordedHearing initial past cut := by
  unfold recordedHearing
  rw [List.foldl_append]
  generalize past.foldl _ initial = current
  induction future generalizing current with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl,later e (.head _),if_true]
    exact ih (fun x mem => later x (.tail _ mem)) current

/-- На седьмой день все платежи уже учтены. При переходе ко второму
моменту в деле появляется возражение поручителя о давности. -/
theorem limitation_within_day_example :
    let a := exampleAt none
    let atPlea : Moment := ⟨7,2⟩
    let facts := recordedHearing none [(atPlea,
      some ({secured := 1, personalLimitation := .expiryPleadedBySurety} : Hearing Nat String))]
    ∃ x y, Composition.Witness (model Nat String) (hearingAt a ⟨7,1⟩ ⟨7,1⟩ facts) x ∧
      Composition.Witness (model Nat String) (hearingAt a atPlea atPlea facts) y ∧
      x.entries = y.entries ∧ x.cash = 40 ∧ y.cash = 40 ∧ x.due = y.due ∧
      x.parts = .ok ⟨10,50⟩ ∧ y.parts = x.parts ∧ x.collection = .ok 10 ∧ y.collection = .ok 0 := by
  exact hearing_example

theorem collectible_bounds [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (day : Nat) (d : DemandFacts) (h : Option (Hearing K P)) (award : Nat)
    (read : f.collectiblePrincipal day d h .securedFirstByAgreement = .ok award) :
    f.terms.check = .ok () ∧ f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true ∧
      award ≤ (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day).balance := by
  unfold RecoveryFile.collectiblePrincipal at read
  cases assess : f.terms.amount day [loanDebt f.loan f.status f.calendar day f.journal {} d] f.journal none h with
  | error err => simp [assess,Except.mapError,bind,Except.bind] at read
  | ok available =>
    cases parts : f.principalParts day .securedFirstByAgreement with
    | error err => simp [assess,parts,Except.mapError,bind,Except.bind] at read
    | ok p =>
      simp [assess,parts,Except.mapError,bind,Except.bind,pure,Except.pure] at read
      unfold RecoveryFile.principalParts at parts
      cases valid : f.terms.check with
      | error err => simp [valid,Except.mapError,bind,Except.bind] at parts
      | ok u =>
        cases u
        cases selected : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor <;>
          cases scope : f.terms.scope <;>
          simp [valid,selected,scope,Except.mapError,bind,Except.bind,pure,Except.pure,
            throw,MonadExceptOf.throw] at parts
        cases parts
        refine ⟨rfl,rfl,?_⟩
        subst award
        apply Nat.le_trans (Nat.min_le_right _ _)
        dsimp only
        split
        · omega
        · cases f.terms.totalPaymentLimit <;> simp [Option.elim] <;> exact Nat.min_le_left _ _

/-- Фактическое зачисление в день оценки в пределах взыскания по ведомости.
Сумма сохраняется, а срок определяет возможность требования поручителя. -/
theorem collection_payment_conserves [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (book : Outcome) (w : Composition.Witness (model K P) a book)
    (award paid payableFrom : Nat) (read : book.collection = .ok award) (within : paid ≤ award) :
    let day := a.cut.day
    let f := withPostings a.history.file a.history.other (book.entries.map PaymentSuretyReplay.Entry.toPosting)
    let g := PaymentSuretyConsistency.creditSuretyPrincipal f day paid
    let balance := fun (x : RecoveryFile K P) =>
      (loanPosition (postedInstallments x.loan x.journal) x.status x.calendar day).balance
    totalBy f.returnedToSurety day ≤ f.paid day →
      balance g + g.unreimbursed day = balance f + f.unreimbursed day ∧
      g.againstDebtor day payableFrom (.originalTerms 0) =
        .ok (Money.paymentDuty f.loan.debtor f.terms.surety id
          (if payableFrom ≤ day then f.unreimbursed day + paid else 0)) := by
  intro day f g balance previous
  obtain ⟨_,_,_,_,col⟩ := w.1
  obtain ⟨valid,selected,cap⟩ := collectible_bounds f day a.history.demand a.history.hearing award (col.symm.trans read)
  have th := PaymentSuretyConsistency.principal_claims_after_transfer f day day paid payableFrom valid selected
  simp only [Nat.le_refl,if_true] at th
  exact th (Nat.le_trans within cap) previous

/-- Расчётная трактовка платежа по прежней оценке. Часть поступления,
которую можно зачесть в капитал, ограничена также взысканием по новой
ведомости. Остальные средства требуют отдельного основания. -/
def principalCredit (cash earlier current : Nat) := min cash (min earlier current)

theorem later_payment_account [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (later known : Moment)
    (afterDay : a.cut.day < later.day) (earlyBook lateBook : Outcome)
    (early : Composition.Witness (model K P) a earlyBook)
    (late : Composition.Witness (model K P) {a with cut := later, knownThrough := known} lateBook)
    (earlier current cash payableFrom : Nat)
    (first : earlyBook.collection = .ok earlier) (last : lateBook.collection = .ok current) :
    let f := withPostings a.history.file a.history.other (lateBook.entries.map PaymentSuretyReplay.Entry.toPosting)
    let credit := principalCredit cash earlier current
    let g := PaymentSuretyConsistency.creditSuretyPrincipal f later.day credit
    let balance := fun (x : RecoveryFile K P) =>
      (loanPosition (postedInstallments x.loan x.journal) x.status x.calendar later.day).balance
    totalBy f.returnedToSurety later.day ≤ f.paid later.day →
      (∀ n, n ≤ cash ∧ n ≤ earlier ∧ n ≤ current ↔ n ≤ credit) ∧
      credit + (cash - credit) = cash ∧
      g.paid a.cut.day = f.paid a.cut.day ∧
      balance g + g.unreimbursed later.day = balance f + f.unreimbursed later.day ∧
      g.againstDebtor later.day payableFrom (.originalTerms 0) =
        .ok (Money.paymentDuty f.loan.debtor f.terms.surety id
          (if payableFrom ≤ later.day then f.unreimbursed later.day + credit else 0)) ∧
      (let opening := withPostings a.history.file a.history.other (earlyBook.entries.map PaymentSuretyReplay.Entry.toPosting)
       earlier ≤ (loanPosition (postedInstallments opening.loan opening.journal) opening.status opening.calendar a.cut.day).balance) := by
  intro f credit g balance previous
  have limits : credit ≤ cash ∧ credit ≤ earlier ∧ credit ≤ current := by
    dsimp [credit,principalCredit]
    omega
  have result := collection_payment_conserves {a with cut := later, knownThrough := known}
    lateBook late current credit payableFrom last limits.2.2 previous
  have invisible := (PaymentSuretyConsistency.surety_principal_transfer f later.day a.cut.day credit).2.2.1
  simp only [Nat.not_le_of_lt afterDay,if_false,Nat.add_zero] at invisible
  obtain ⟨_,_,_,_,col⟩ := early.1
  let es := earlyBook.entries.map PaymentSuretyReplay.Entry.toPosting
  let base := withPostings a.history.file a.history.other es
  have cap := (collectible_bounds base a.cut.day a.history.demand a.history.hearing earlier (col.symm.trans first)).2.2
  exact ⟨fun n => by dsimp [credit,principalCredit]; omega,by omega,invisible,result.1,result.2,cap⟩

set_option maxRecDepth 8192 in
/-- Вчера взыскивалось 10. Сегодня второй платёж должника закрыл
остаток первого займа, и из предложенных поручителем 10 в капитал идёт 0. -/
theorem later_payment_example :
    let a := exampleAt none
    let later : Assessment (History Nat String) Unit := {a with cut := ⟨8,0⟩, knownThrough := ⟨8,0⟩}
    ∃ x y, Composition.Witness (model Nat String) a x ∧ Composition.Witness (model Nat String) later y ∧
      x.collection = .ok 10 ∧ y.collection = .ok 0 ∧ y.due .first = 0 ∧
      principalCredit 10 10 0 = 0 := by
  intro a later
  obtain ⟨x,_,wx,_,_,_,_,_,_,_,old,_⟩ := hearing_example
  let es : List PaymentSuretyReplay.Entry := [⟨⟨7,⟨40,0⟩⟩,0⟩,⟨⟨8,⟨60,0⟩⟩,0⟩]
  have run : PaymentSuretyReplay.replay later.history.file later.history.other 0 later.history.payments = .ok es := rfl
  have tr := (PaymentSuretyReplay.replay_iff_trace ..).mp run
  obtain ⟨y,wy⟩ := book_realizable later ⟨rfl,(by decide : (2 : Nat) ≠ 1),
    (PaymentSuretyReplay.admissible_iff_trace ..).mpr ⟨es,tr⟩⟩
  obtain ⟨actual,_,due,_,col⟩ := wy.1
  have eq := Except.ok.inj (((PaymentSuretyReplay.replay_iff_trace ..).mpr actual).symm.trans run)
  refine ⟨x,y,wx,wy,old,?_,?_,rfl⟩
  · rw [col,eq]
    dsimp [later,a,es,exampleAt,withPostings,List.map,List.append]
    rfl
  · rw [due,eq]; rfl

end Obligations.Audit.PaymentSuretyHearing
