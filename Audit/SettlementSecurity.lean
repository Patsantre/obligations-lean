import Audit.SettlementBook
import Audit.PaymentSuretyHearing

namespace Obligations.Audit.SettlementSecurity
open Consistency Composition SettlementBook SettlementPaths SettlementReview
open PaymentSuretyHistory PaymentSuretyConsistency PaymentSuretyHearing Security Surety
open PaymentSuretyBook (History Outcome book_realizable possible_unique)

variable {I K P : Type} [DecidableEq I] [DecidableEq K] [DecidableEq P]
  (rs : I → SettlementReview.Record) (is : List I) (ps : List (Entry I))
  (n : I → Option Nat) (i : I) (h : SuretyConsistency.FilingBounds)

def date : Projection (History K P) Unit Unit Unit := ⟨fun _ => (),id⟩

/-- Отдельная выписка поступлений после проводок по займам.
Строка i относится к поручительству по первому займу. -/
def linked (K P : Type) [DecidableEq K] [DecidableEq P] :=
  Composition.model (PaymentSuretyBook.model K P) (SettlementBook.model rs is ps n)
    Projection.identity date (fun _ loan _ =>
      rs i = .filed h ∧ loan.collection = .ok h.collectible)

variable (a : Assessment (History K P) Unit) (loan : Outcome)

theorem exact (roster : Roster is) (filed : rs i = .filed h)
    (w : Witness (PaymentSuretyBook.model K P) a loan) :
    (audit rs is ps n (date a) = true ∧ loan.collection = .ok h.collectible) ↔
      domain rs (date a) ∧ ∃ out, Witness (linked rs is ps n i h K P) a out := by
  rw [audit_iff _ _ _ _ roster]
  constructor
  · rintro ⟨⟨ok,o,v⟩,read⟩
    exact ⟨ok,(loan,o),(Composition.witness_iff ..).mpr ⟨w,v,filed,read⟩⟩
  · rintro ⟨ok,⟨other,o⟩,joined⟩
    obtain ⟨u,v,_,read⟩ := (Composition.witness_iff ..).mp joined
    have same : loan = other := possible_unique (a := a) w.1 u.1
    exact ⟨⟨ok,o,v⟩,same.symm ▸ read⟩

def base (a : Assessment (History K P) Unit) (loan : Outcome) :=
  withPostings a.history.file a.history.other (loan.entries.map PaymentSuretyReplay.Entry.toPosting)

def principal (f : RecoveryFile K P) (day : Nat) :=
  (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day).balance

theorem numeric (x : Option Nat) (ok : allowed (.filed h) x = true) :
    ∃ d, x = some d ∧ d ≤ h.collectible := by
  cases x with
  | none => contradiction
  | some d =>
    simp [allowed,fits] at ok
    exact ⟨d,rfl,Nat.le_trans ok.2 (Nat.min_le_left ..)⟩

theorem credit (roster : Roster is) (ok : domain rs (date a))
    (out : Results rs ps n)
    (w : Witness (linked rs is ps n i h K P) a (loan,out)) :
    ∃ d, n i = some d ∧ d ≤ h.collectible ∧
      (out i).1 = result d (cash ps i) ∧
      min (cash ps i) d ≤ principal (base a loan) a.cut.day := by
  obtain ⟨u,v,filed,read⟩ := (Composition.witness_iff ..).mp w
  have item := ((assemble rs is ps n roster (date a) out).mp v).2 i
  have allowedHere := (one _ _ _ _ (ok i)).mpr ⟨_,item⟩
  have line := exactLedger _ _ _ _ _ item
  change rs i = SettlementReview.Record.filed h at filed
  rw [filed] at allowedHere
  obtain ⟨d,eq,cap⟩ := numeric h _ allowedHere
  have col := u.1.2.2.2.2
  have limit := (collectible_bounds (base a loan) a.cut.day a.history.demand a.history.hearing
    h.collectible (col.symm.trans read)).2.2
  exact ⟨d,eq,cap,line.trans (congrArg (fun x => SettlementSeries.ledger x (cash ps i)) eq),
    Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans cap limit)⟩

/-- Зачтённая часть ровно один раз уменьшает капитал у прежнего кредитора.
Излишек не увеличивает перешедшее требование. -/
theorem transfer (roster : Roster is) (ok : domain rs (date a))
    (out : Results rs ps n)
    (w : Witness (linked rs is ps n i h K P) a (loan,out)) (payableFrom : Nat) :
    let day := a.cut.day
    let f := base a loan
    let paid := amount (out i).1 .credited
    let g := creditSuretyPrincipal f day paid
    paid + amount (out i).1 .excess = cash ps i ∧
    principal g day + paid = principal f day ∧
    g.paid day = f.paid day + paid ∧
    (totalBy f.returnedToSurety day ≤ f.paid day →
      g.unreimbursed day = f.unreimbursed day + paid ∧
      principal g day + g.unreimbursed day = principal f day + f.unreimbursed day ∧
      g.againstDebtor day payableFrom (.originalTerms 0) =
        .ok (Money.paymentDuty f.loan.debtor f.terms.surety id
          (if payableFrom ≤ day then f.unreimbursed day + paid else 0))) := by
  intro day f paid g
  obtain ⟨d,_,cap,line,limit⟩ := credit rs is ps n i h a loan roster ok out w
  have eq : paid = min (cash ps i) d := by dsimp only [paid]; rw [line]; rfl
  have within : paid ≤ h.collectible := eq.symm ▸ Nat.le_trans (Nat.min_le_right ..) cap
  have bound : paid ≤ principal f day := eq.symm ▸ limit
  have move := surety_principal_transfer f day day paid
  simp only [Nat.le_refl,if_true] at move
  have less : principal g day = principal f day - paid := move.1
  refine ⟨?_,less ▸ ?_,move.2.2.1,?_⟩
  · rw [eq,line]
    change min (cash ps i) d + (cash ps i - min (cash ps i) d) = cash ps i
    omega
  · omega
  · intro prev
    obtain ⟨u,_,_,read⟩ := (Composition.witness_iff ..).mp w
    exact ⟨move.2.2.2 prev,collection_payment_conserves a loan u h.collectible paid
      payableFrom read within prev⟩

/-- Выбор сумм до появления последующей выписки. Несовпадение её
исходного предела с оценкой по займу обнаруживается и при нулевом платеже. -/
theorem beforeReceipts (roster : Roster is) (ok : domain rs (date a)) (filed : rs i = .filed h)
    (w : Witness (PaymentSuretyBook.model K P) a loan) :
    ∃ choice : I → Option Nat, (∀ j, choice j = none ↔ missing (rs j) = true) ∧
      ∀ book : List (Entry I),
      (∃ o, Witness (linked rs is book choice i h K P) a o) ↔
        check book = true ∧ loan.collection = .ok h.collectible := by
  obtain ⟨choice,gap,all⟩ := joint rs is roster (date a) ok
  refine ⟨choice,gap,?_⟩
  intro book
  constructor
  · rintro ⟨⟨other,out⟩,joined⟩
    obtain ⟨u,v,_,read⟩ := (Composition.witness_iff ..).mp joined
    have same : loan = other := possible_unique (a := a) w.1 u.1
    exact ⟨(check_iff book).mpr ((assemble _ _ _ _ roster (date a) out).mp v).1,same.symm ▸ read⟩
  · rintro ⟨clean,read⟩
    obtain ⟨o,v⟩ := (all book).mpr clean (date a) ok
    exact ⟨(loan,o),(Composition.witness_iff ..).mpr ⟨w,v,filed,read⟩⟩

def journal :=
  let f := a.history
  PaymentSuretyReplay.replay f.file f.other f.previous
    (f.payments.filter fun p => decide (p.day ≤ a.cut.day))

def collect (es : List PaymentSuretyReplay.Entry) :=
  let f := a.history
  let posted := withPostings f.file f.other (es.map PaymentSuretyReplay.Entry.toPosting)
  posted.collectiblePrincipal a.cut.day f.demand f.hearing .securedFirstByAgreement

inductive AssessmentResult where
  | invalidDate
  | sameLoan
  | journalFailure (why : PaymentSuretyReplay.Issue)
  | collectionFailure (why : EndIssue)
  | limit (amount : Nat)

def assess : AssessmentResult :=
  if a.knownThrough.before a.cut then .invalidDate
  else if a.history.other.id = a.history.file.loan.id then .sameLoan
  else match journal a with
  | .error e => .journalFailure e
  | .ok es => match collect a es with
    | .error e => .collectionFailure e
    | .ok d => .limit d

theorem assess_iff (d : Nat) :
    assess a = .limit d ↔ (PaymentSuretyBook.model K P).admissible a ∧
      ∃ o, Witness (PaymentSuretyBook.model K P) a o ∧ o.collection = .ok d := by
  constructor
  · intro test
    unfold assess at test
    split at test
    · contradiction
    rename_i clock
    split at test
    · contradiction
    rename_i diff
    cases run : journal a with
    | error err => rw [run] at test; contradiction
    | ok es =>
      have valid : (PaymentSuretyBook.model K P).admissible a :=
        ⟨by simpa using clock,diff,(PaymentSuretyReplay.admissible_iff_trace ..).mpr
          ⟨es,(PaymentSuretyReplay.replay_iff_trace ..).mp run⟩⟩
      obtain ⟨o,w⟩ := book_realizable a valid
      have actual : journal a = .ok o.entries :=
        (PaymentSuretyReplay.replay_iff_trace ..).mpr w.1.1
      have eq := Except.ok.inj (actual.symm.trans run)
      refine ⟨valid,o,w,?_⟩
      have col : o.collection = collect a o.entries := w.1.2.2.2.2
      rw [col,eq]
      rw [run] at test
      dsimp only at test
      cases c : collect a es with
      | error err => rw [c] at test; contradiction
      | ok v => rw [c] at test; exact congrArg Except.ok (AssessmentResult.limit.inj test)
  · rintro ⟨valid,o,w,read⟩
    have actual : journal a = .ok o.entries := (PaymentSuretyReplay.replay_iff_trace ..).mpr w.1.1
    have col : collect a o.entries = .ok d := w.1.2.2.2.2.symm.trans read
    simp [assess,valid.1,valid.2.1,actual,col]

def checkLinked :=
  match assess a with
  | .limit d => decide (d = h.collectible) && audit rs is ps n (date a)
  | _ => false

theorem checkLinked_iff (roster : Roster is) (filed : rs i = .filed h) :
    checkLinked rs is ps n h a = true ↔
      (linked rs is ps n i h K P).admissible a ∧
      ∃ o, Witness (linked rs is ps n i h K P) a o := by
  have formula : checkLinked rs is ps n h a = true ↔
      assess a = .limit h.collectible ∧ audit rs is ps n (date a) = true := by
    unfold checkLinked
    cases assess a <;> simp
  rw [formula,assess_iff]
  constructor
  · rintro ⟨⟨valid,o,w,cap⟩,test⟩
    obtain ⟨ok,yes⟩ := (exact rs is ps n i h a o roster filed w).mp ⟨test,cap⟩
    exact ⟨⟨valid,ok⟩,yes⟩
  · rintro ⟨⟨valid,ok⟩,⟨o,out⟩,w⟩
    obtain ⟨u,v,_,cap⟩ := (Composition.witness_iff ..).mp w
    exact ⟨⟨valid,o,u,cap⟩,(audit_iff rs is ps n roster (date a)).mpr ⟨ok,out,v⟩⟩

def checkSelected :=
  match rs i with
  | .filed bounds => checkLinked rs is ps n bounds a
  | _ => false

theorem selected_iff (roster : Roster is) :
    checkSelected rs is ps n i a = true ↔
      ∃ bounds, (linked rs is ps n i bounds K P).admissible a ∧
        ∃ o, Witness (linked rs is ps n i bounds K P) a o := by
  constructor
  · intro test
    unfold checkSelected at test
    split at test
    · rename_i b eq
      exact ⟨b,(checkLinked_iff rs is ps n i b a roster eq).mp test⟩
    · contradiction
  · rintro ⟨b,ok,o,w⟩
    have eq : rs i = .filed b := ((Composition.witness_iff ..).mp w).2.2.1
    unfold checkSelected
    rw [eq]
    exact (checkLinked_iff rs is ps n i b a roster eq).mpr ⟨ok,o,w⟩

/-- Параметр k обозначает вариант установления объёма предъявленного
требования. Выбор k не зависит от суммы следующего платежа. -/
def choose (k : Nat) :=
  min h.collectible (min (h.lower + k) (h.upper + h.concurrent))

theorem range (order : h.lower ≤ h.upper) (d : Nat) :
    fits (.filed h) d = true ↔ ∃ k, choose h k = d := by
  simp only [fits,decide_eq_true_eq,choose]
  constructor
  · intro valid
    exact ⟨d - h.lower,by omega⟩
  · rintro ⟨k,rfl⟩; omega

def revised (j : I) := if j = i then SettlementReview.Record.filed h else rs j
def resolved (k : Nat) (j : I) := if j = i then some (choose h k) else n j

theorem onDate (ok : domain rs (date a))
    (other : ∀ j, j ≠ i → allowed (rs j) (n j) = true)
    (order : h.lower ≤ h.upper) (read : assess a = .limit h.collectible)
    (k : Nat) :
    checkSelected (revised rs i h) is ps (resolved n i h k) i a = check ps := by
  have clock := ((assess_iff a _).mp read).1.1
  have all : (is.all fun j => eligible (revised rs i h j) (date a) &&
      allowed (revised rs i h j) (resolved n i h k j)) = true := by
    apply List.all_eq_true.mpr
    intro j _
    rw [Bool.and_eq_true]
    by_cases same : j = i
    · subst j
      simp only [revised,resolved,if_true]
      exact ⟨(eligible_iff ..).mpr ⟨clock,order⟩,(range h order _).mpr ⟨k,rfl⟩⟩
    · simp only [revised,resolved,if_neg same]
      exact ⟨(eligible_iff ..).mpr (ok j),other j same⟩
  have slot : revised rs i h i = .filed h := by simp [revised]
  simp only [checkSelected,slot,checkLinked,read,decide_eq_true rfl,Bool.true_and,audit,all,
    Bool.and_true]
  simp

/-- Одно семейство вариантов для всех допустимых срезов и любых
уточнённых границ. Ошибка расчёта поручительства не превращается в ноль. -/
theorem acrossDates (roster : Roster is) (start : Date) (valid : domain rs start)
    (K P : Type) [DecidableEq K] [DecidableEq P] :
    ∃ choice : I → Option Nat, (∀ j, choice j = none ↔ missing (rs j) = true) ∧
      ∀ t : Assessment (History K P) Unit, (PaymentSuretyBook.model K P).admissible t →
      ∀ limit, assess t = .limit limit →
      ∀ bounds : SuretyConsistency.FilingBounds, bounds.collectible = limit →
      bounds.lower ≤ bounds.upper → ∀ k (book : List (Entry I)),
        check book = true ↔
          let m := linked (revised rs i bounds) is book (resolved choice i bounds k) i bounds K P
          m.admissible t ∧ ∃ out, Witness m t out := by
  obtain ⟨choice,proof⟩ := Classical.axiomOfChoice fun j => uniform (rs j) 0 start (valid j)
  refine ⟨choice,fun j => (proof j).2,?_⟩
  intro t adm limit read bounds e order k book
  subst limit
  have ok : domain rs (date t) := by
    intro j
    have old := (eligible_iff _ _).mpr (valid j)
    have clock : (date t).knownThrough.before (date t).cut = false := adm.1
    apply (eligible_iff ..).mp
    unfold eligible at *
    rw [clock]
    rw [(valid j).1] at old
    exact old
  have allowedAll (j) (_ : j ≠ i) : allowed (rs j) (choice j) = true :=
    (one _ _ 0 _ (valid j)).mpr ((proof j).1 start (valid j))
  rw [← onDate rs is book choice i bounds t ok allowedAll order read k]
  have slot : revised rs i bounds i = .filed bounds := by simp [revised]
  unfold checkSelected
  rw [slot]
  exact checkLinked_iff _ _ _ _ _ _ _ roster slot

end Obligations.Audit.SettlementSecurity
