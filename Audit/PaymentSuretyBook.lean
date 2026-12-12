import Audit.PaymentSuretyReplay

namespace Obligations.Audit.PaymentSuretyBook
open Consistency PaymentAllocation Surety Security PaymentSuretyReplay PaymentSuretyHistory

structure History (K P : Type) where
  file : RecoveryFile K P
  other : Installments K P
  previous : Nat
  payments : List Payment
  demand : DemandFacts := {}
  hearing : Option (Hearing K P) := none

private def visible (h : History K P) (day : Nat) :=
  h.payments.filter (fun p => decide (p.day ≤ day))

inductive Claim where
  | journal | cash | due (side : Side) | secured | collection

inductive Finding where
  | entries (es : List Entry)
  | money (n : Nat)
  | parts (result : Except EndIssue PrincipalParts)
  | recoverable (result : Except EndIssue Nat)

inductive Rule where
  | allocation | receipts | schedule | parts | agreedLimit | demand | collectionLimit

structure Outcome where
  entries : List Entry
  cash : Nat
  due : Side → Nat
  parts : Except EndIssue PrincipalParts
  collection : Except EndIssue Nat

private def account [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P) (day : Nat) :=
  (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day,
   (postedInstallments other f.journal).position day)

private def dueAt [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P) (day : Nat) : Side → Nat
  | .first => (account f other day).1.due
  | .second => (account f other day).2.due

private def share (side : Side) (e : Posting) : Nat := match side with
  | .first => e.shares.first | .second => e.shares.second

private def accounted (es : List Entry) (day : Nat) :=
  credited (share .first) day (es.map Entry.toPosting) + credited (share .second) day (es.map Entry.toPosting) +
    sumThrough (fun e : Entry => e.day) Entry.unapplied day es

private def limitParts [DecidableEq K] (h : History K P) (day : Nat) (es : List Entry)
    (initial : PrincipalParts) : PrincipalParts :=
  let posted := es.map Entry.toPosting
  let balance := (account h.file h.other day).1.balance - credited (share .first) day posted
  let used := credited (fun e => if h.file.terms.effectiveFrom ≤ e.day then e.shares.first else 0) day posted
  let secured := min balance (initial.secured - used)
  ⟨secured,balance-secured⟩

/-- Дневной срез с договорным приоритетом обеспеченной части основного долга.
Обстоятельства каждого платежа заданы в исходной истории. -/
def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Rule Claim Finding Outcome where
  admissible a := let h := a.history
    a.knownThrough.before a.cut = false ∧ h.other.id ≠ h.file.loan.id ∧
      admissiblePayments h.file h.other h.previous (visible h a.cut.day)
  possible a o := let h := a.history
    let day := a.cut.day
    let updated := withPostings h.file h.other (o.entries.map Entry.toPosting)
    Trace h.other h.file h.previous (visible h day) o.entries ∧ o.cash = accounted o.entries day ∧
      o.due = dueAt updated h.other day ∧ o.parts = updated.principalParts day .securedFirstByAgreement ∧
      o.collection = updated.collectiblePrincipal day h.demand h.hearing .securedFirstByAgreement
  derives a rule claim finding := let h := a.history
    let day := a.cut.day
    let ps := visible h day
    let run := replay h.file h.other h.previous ps
    match rule,claim,finding with
    | .allocation,.journal,.entries es => run = .ok es
    | .receipts,.cash,.money n => n = sumThrough Payment.day Payment.cash day ps
    | .schedule,.due side,.money n => ∃ es, run = .ok es ∧
        n = dueAt h.file h.other day side - credited (share side) day (es.map Entry.toPosting)
    | .parts,.secured,.parts result => ∃ es, run = .ok es ∧
        result = (withPostings h.file h.other (es.map Entry.toPosting)).principalParts day .securedFirstByAgreement
    | .agreedLimit,.secured,.parts result => ∃ es initial, run = .ok es ∧
        h.file.principalParts day .securedFirstByAgreement = .ok initial ∧ result = .ok (limitParts h day es initial)
    | .demand,.collection,.recoverable result => ∃ es, run = .ok es ∧
        result = (withPostings h.file h.other (es.map Entry.toPosting)).collectiblePrincipal day h.demand h.hearing
          .securedFirstByAgreement
    | .collectionLimit,.collection,.recoverable result => ∃ es initial, run = .ok es ∧
        h.file.principalParts day .securedFirstByAgreement = .ok initial ∧
        result = ((withPostings h.file h.other (es.map Entry.toPosting)).collectiblePrincipal day h.demand h.hearing).map
          (fun amount => min amount (limitParts h day es initial).secured)
    | _,_,_ => False
  satisfies o c f := match c,f with
    | .journal,.entries es => es = o.entries
    | .cash,.money n => n = o.cash
    | .due side,.money n => n = o.due side
    | .secured,.parts result => result = o.parts
    | .collection,.recoverable result => result = o.collection
    | _,_ => False
  gap _ _ := False

private theorem collectible_with_parts [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (day : Nat) (demand : DemandFacts) (hearing : Option (Hearing K P)) (parts : PrincipalParts)
    (read : f.principalParts day .securedFirstByAgreement = .ok parts) :
    f.collectiblePrincipal day demand hearing .securedFirstByAgreement =
      (f.collectiblePrincipal day demand hearing).map (fun amount => min amount parts.secured) := by
  let debt := loanDebt f.loan f.status f.calendar day f.journal {} demand
  let assessment := (f.terms.amount day [debt] f.journal none hearing).mapError EndIssue.terms
  change (assessment.bind (fun n => (f.principalParts day .securedFirstByAgreement).bind
    (fun p => .ok (min n p.secured)))) = (assessment.bind Except.ok).map (fun n => min n parts.secured)
  rw [read]
  cases assessment <;> rfl

theorem book_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a valid
  let h := a.history
  let day := a.cut.day
  obtain ⟨es,tr⟩ := (admissible_iff_trace ..).mp valid.2.2
  have run := (replay_iff_trace ..).mpr tr
  let updated := withPostings h.file h.other (es.map Entry.toPosting)
  let o : Outcome := ⟨es,accounted es day,dueAt updated h.other day,updated.principalParts day .securedFirstByAgreement,
    updated.collectiblePrincipal day h.demand h.hearing .securedFirstByAgreement⟩
  refine ⟨o,⟨tr,rfl,rfl,rfl,rfl⟩,?_⟩
  intro rule claim finding law
  cases rule <;> cases claim <;> cases finding <;> try exact False.elim law
  · exact Except.ok.inj (law.symm.trans run)
  · exact law.trans (cash_conserved _ _ _ _ _ run day)
  · obtain ⟨alt,ok,rfl⟩ := law
    cases Except.ok.inj (ok.symm.trans run)
    have pos := positions_after_postings h.file h.other valid.2.1 (es.map Entry.toPosting) day
    rename_i side
    cases side <;> first | exact pos.2.1.symm | exact pos.2.2.2.symm
  · obtain ⟨alt,ok,rfl⟩ := law
    cases Except.ok.inj (ok.symm.trans run)
    rfl
  · obtain ⟨alt,initial,ok,read,rfl⟩ := law
    cases Except.ok.inj (ok.symm.trans run)
    exact (agreed_parts_after_postings h.file h.other valid.2.1 _ day initial read).symm

  · obtain ⟨alt,ok,rfl⟩ := law
    cases Except.ok.inj (ok.symm.trans run)
    rfl
  · obtain ⟨alt,initial,ok,read,rfl⟩ := law
    cases Except.ok.inj (ok.symm.trans run)
    exact (collectible_with_parts updated day h.demand h.hearing (limitParts h day es initial)
      (agreed_parts_after_postings h.file h.other valid.2.1 _ day initial read)).symm

theorem possible_unique [DecidableEq K] [DecidableEq P] {a : Assessment (History K P) Unit}
    {x y : Outcome} (left : (model K P).possible a x) (right : (model K P).possible a y) : x = y := by
  obtain ⟨xe,xc,xd,xp,xr⟩ := x
  obtain ⟨ye,yc,yd,yp,yr⟩ := y
  dsimp only [model] at left right
  obtain ⟨tx,rfl,rfl,rfl,rfl⟩ := left
  obtain ⟨ty,rfl,rfl,rfl,rfl⟩ := right
  have eq := Except.ok.inj (((replay_iff_trace ..).mpr tx).symm.trans ((replay_iff_trace ..).mpr ty))
  cases eq
  rfl

private theorem no_visible_after [DecidableEq K] {other : Installments K P}
    {f : RecoveryFile K P} {prev : Nat} {ps : List Payment} {es : List Entry}
    (tr : Trace other f prev ps es) (cut : Nat) (past : cut < prev) :
    ps.filter (fun p => decide (p.day ≤ cut)) = [] := by
  induction tr with
  | nil => rfl
  | @cons _ _ p _ _ _ valid _ ih =>
    have later := Nat.lt_of_lt_of_le past valid.1
    simp [List.filter,Nat.not_le.mpr later,ih later]

private theorem visible_prefix [DecidableEq K] {other : Installments K P}
    {f : RecoveryFile K P} {prev : Nat} {ps : List Payment} {es : List Entry}
    (tr : Trace other f prev ps es) (cut : Nat) :
    ps.filter (fun p => decide (p.day ≤ cut)) = ps.takeWhile (fun p => decide (p.day ≤ cut)) := by
  induction tr with
  | nil => rfl
  | @cons _ _ p _ _ _ _ tail ih =>
    by_cases included : p.day ≤ cut
    · simp [List.filter,List.takeWhile,included,ih]
    · simp [List.filter,List.takeWhile,included,no_visible_after tail cut (Nat.lt_of_not_ge included)]

private theorem visible_twice (ps : List Payment) (early late : Nat) (ordered : early ≤ late) :
    (ps.filter (fun p => decide (p.day ≤ late))).filter (fun p => decide (p.day ≤ early)) =
      ps.filter (fun p => decide (p.day ≤ early)) := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    by_cases first : p.day ≤ early
    · simp [List.filter,first,Nat.le_trans first ordered,ih]
    · by_cases last : p.day ≤ late <;> simp [List.filter,first,last,ih]

/-- Ведомость на прежнюю дату восстанавливается из начального отрезка
поздней ведомости. Остатки и взыскание пересчитываются на выбранную дату. -/
def bookThrough [DecidableEq K] [DecidableEq P] (h : History K P) (finalBook : Outcome) (day : Nat) : Outcome :=
  let es := finalBook.entries.takeWhile (fun e => decide (e.day ≤ day))
  let f := withPostings h.file h.other (es.map Entry.toPosting)
  ⟨es,accounted es day,dueAt f h.other day,f.principalParts day .securedFirstByAgreement,
    f.collectiblePrincipal day h.demand h.hearing .securedFirstByAgreement⟩

/-- Все дневные срезы произвольной допустимой истории имеют согласованные
исходы, однозначно восстанавливаемые по одному итоговому журналу. -/
theorem history_books_joint [DecidableEq K] [DecidableEq P] (a : Assessment (History K P) Unit)
    (valid : (model K P).admissible a) :
    ∃ finalBook, Composition.Witness (model K P) a finalBook ∧
      ∀ cut known : Moment, cut.day ≤ a.cut.day → known.before cut = false →
        let early := {a with cut := cut, knownThrough := known}
        let projected := bookThrough a.history finalBook cut.day
        Composition.Witness (model K P) early projected ∧
          ∀ o, Composition.Witness (model K P) early o → o = projected := by
  obtain ⟨finalBook,w⟩ := book_realizable a valid
  refine ⟨finalBook,w,?_⟩
  intro cut known ordered clock early projected
  have tr := w.1.1
  have run := replay_through_day _ _ _ _ _ ((replay_iff_trace ..).mpr tr) cut.day
  rw [← visible_prefix tr cut.day] at run
  change replay _ _ _ (((a.history.payments.filter _).filter _)) = _ at run
  rw [visible_twice _ _ _ ordered] at run
  have initial := (replay_iff_trace ..).mp run
  have ev : (model K P).admissible early :=
    ⟨clock,valid.2.1,(admissible_iff_trace ..).mpr ⟨_,initial⟩⟩
  have poss : (model K P).possible early projected := ⟨initial,rfl,rfl,rfl,rfl⟩
  obtain ⟨o,wo⟩ := book_realizable early ev
  cases possible_unique wo.1 poss
  exact ⟨wo,fun _ other => possible_unique other.1 wo.1⟩

private def loan (key amount : Nat) : Installments Nat String :=
  ⟨key,"компания","банк",1,amount,[⟨5,amount⟩],by simp,[]⟩

def exampleAt (hearing : Option (Hearing Nat String)) : Assessment (History Nat String) Unit :=
  let file : RecoveryFile Nat String := {
    loan := loan 1 100
    terms := {
      id := 7, debtor := "компания", creditor := "банк", surety := "поручитель"
      formation := .writtenAgreement, scope := .specified 1, effectiveFrom := 1,totalPaymentLimit := some 50}}
  let p : Payment := ⟨7,40,⟨.dated 5 5,.securedOtherwise,.unsecured,fun _ => false,.atPayment .first⟩⟩
  ⟨⟨file,loan 2 60,0,[p,{p with day := 8,cash := 60}],{},hearing⟩,⟨7,0⟩,⟨7,0⟩,()⟩

private theorem example_outcome (hearing : Option (Hearing Nat String)) :
    let a := exampleAt hearing
    let es : List Entry := [⟨⟨7,⟨40,0⟩⟩,0⟩]
    let updated := withPostings a.history.file a.history.other (es.map Entry.toPosting)
    ∃ o, Composition.Witness (model Nat String) a o ∧ o.entries = es ∧ o.cash = 40 ∧
      o.due .first = 60 ∧ o.due .second = 60 ∧ o.parts = .ok ⟨10,50⟩ ∧
      o.collection = updated.collectiblePrincipal 7 {} hearing .securedFirstByAgreement := by
  intro a es updated
  have run : replay a.history.file a.history.other 0 (visible a.history 7) = .ok es := rfl
  have tr := (replay_iff_trace ..).mp run
  obtain ⟨o,w⟩ := book_realizable a ⟨rfl,(by decide : (2 : Nat) ≠ 1),(admissible_iff_trace ..).mpr ⟨es,tr⟩⟩
  obtain ⟨other,c,d,p,r⟩ := w.1
  have eq := Except.ok.inj (((replay_iff_trace ..).mpr other).symm.trans run)
  refine ⟨o,w,eq,?_,?_,?_,?_,?_⟩
  · rw [c,eq]; rfl
  · rw [d,eq]; rfl
  · rw [d,eq]; rfl
  · rw [p,eq]; rfl
  · rw [r,eq]; rfl

/-- Возражение о давности меняет взыскание на той же платёжной истории,
сохраняя журнал, суммы долгов и обеспеченную часть. -/
theorem hearing_example :
    let pleaded : Option (Hearing Nat String) := some {secured := 1,personalLimitation := .expiryPleadedBySurety}
    ∃ x y, Composition.Witness (model Nat String) (exampleAt none) x ∧
      Composition.Witness (model Nat String) (exampleAt pleaded) y ∧
      x.entries = y.entries ∧ x.cash = 40 ∧ y.cash = 40 ∧ x.due = y.due ∧
      x.parts = .ok ⟨10,50⟩ ∧ y.parts = x.parts ∧ x.collection = .ok 10 ∧ y.collection = .ok 0 := by
  intro pleaded
  obtain ⟨x,wx,ex,cx,xf,xs,px,rx⟩ := example_outcome none
  obtain ⟨y,wy,ey,cy,yf,ys,py,ry⟩ := example_outcome pleaded
  exact ⟨x,y,wx,wy,ex.trans ey.symm,cx,cy,funext (fun side => by cases side <;> simp_all),
    px,py.trans px.symm,rx,ry⟩

end Obligations.Audit.PaymentSuretyBook
