import Audit.NovationSetoff
import Audit.Determined

namespace Obligations.Audit.NovationSurety
open Consistency Surety

/-- Все поручители одного денежного обязательства используют одну книгу и один
журнал прежних поступлений. Реконструкция охватывает только основной долг. -/
structure File (I P : Type) where
  base : Discharge.Book String P
  deed : Novation.Deed P
  notices : List (Setoff.Notice P)
  prior : I → Terms String P
  receipts : List (Receipt String)
  hearing : I → Hearing String P
  demand : I → DemandFacts
  impairment : I → Option (String × Impairment)

/-- Промежуточные расчёты проверяются по исходным документам. -/
structure History (I P : Type) extends File I P where
  changed : Novation.Result P
  ledger : Setoff.Result P
  balance : Nat

structure Outcome (I P : Type) where
  sequence : NovationSetoff.Outcome P
  balance : Nat
  awards : I → Option (SuretyConsistency.Outcome P)

variable {I P : Type} [DecidableEq P]

def sequence (h : History I P) : NovationSetoff.History P :=
  ⟨h.base,h.deed,h.changed.book,h.notices⟩

def due (h : History I P) :=
  if h.ledger.asOf.before h.deed.replacement.firstLate then 0 else h.balance

def debt (h : History I P) (i : I) : Debt String P :=
  let k := h.deed.replacement.target
  ⟨k.duty,k.debtor,k.creditor,due h,{},h.demand i⟩

def continued (h : History I P) (i : I) := h.changed.suretyTerms (h.prior i)

def localFile (h : History I P) (i : I) : SuretyConsistency.History String P :=
  ⟨(continued h i).getD (h.prior i),[debt h i],h.receipts,h.impairment i,h.hearing i⟩

def domain (a : Assessment (History I P) Unit) :=
  let h := a.history
  a.cut = a.knownThrough ∧
  (∃ unit, h.deed.replacement.terms.subject = .money unit) ∧
  h.deed.apply h.base a.cut a.knownThrough = .ok h.changed ∧ h.changed.status = .replaced ∧
  Setoff.evaluate h.changed.book h.notices a.knownThrough = .ok h.ledger ∧
  h.ledger.remaining h.deed.replacement.target a.cut = .ok h.balance

def possible (a : Assessment (History I P) Unit) (o : Outcome I P) :=
  let h := a.history
  NovationSetoff.possible ⟨sequence h,a.cut,a.knownThrough,()⟩ o.sequence ∧
  o.sequence.changed = h.changed ∧ o.sequence.ledger = h.ledger ∧
  o.balance = h.balance ∧ ∀ i, (o.awards i).isSome = (continued h i).isSome

inductive Section where | six | seven | eight | nine
def number : Section → Paragraphs.Paragraph
  | .six => ⟨.security,5⟩
  | .seven => ⟨.security,6⟩
  | .eight => ⟨.security,7⟩
  | .nine => ⟨.security,8⟩

abbrev View (I P : Type) := Sum (NovationSetoff.View P) (I × Section)

def paragraph : View I P → Paragraphs.Paragraph
  | .inl v => NovationSetoff.paragraph v
  | .inr (_,s) => number s

/-- При отсутствии переноса проекция не применяется. В общем исходе
тогда стоит none, а не решение о взыскании нуля. -/
private def readAward (p : P) (x : Option (SuretyConsistency.Outcome P)) :=
  x.getD ⟨False,p,p,.error .noAgreement⟩

def parts (I P : Type) [DecidableEq P] : View I P → Family.Part (History I P) Unit (Outcome I P)
  | .inl v =>
    let part := NovationSetoff.parts P v
    {Family.part part.localModel ⟨fun h => part.inputs.facts (sequence h),part.inputs.reading⟩
      (fun o => part.outcome o.sequence) with
      applies := fun a => part.applies ⟨sequence a.history,a.cut,a.knownThrough,()⟩}
  | .inr (i,_) =>
    {Family.part SuretyConsistency.model ⟨fun h => localFile h i,id⟩
      (fun o : Outcome I P => readAward o.sequence.changed.deed.debtor (o.awards i)) with
      applies := fun a => (continued a.history i).isSome = true}

theorem registered (v : View I P) :
    Paragraphs.Specializes (parts I P v).localModel (Paragraphs.entry (paragraph v)).statement := by
  rcases v with v | ⟨i,s⟩
  · exact NovationSetoff.registered v
  · cases s <;> repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

def applications (I P : Type) [DecidableEq P] :
    ParagraphSources.Applications (View I P) (History I P) Unit (Outcome I P) :=
  ⟨paragraph,parts I P,registered⟩

def model (I P : Type) [DecidableEq P] := Family.model (parts I P) domain possible

def review (a : Assessment (History I P) Unit) (i : I) :
    Assessment (SuretyConsistency.History String P) Unit :=
  ⟨localFile a.history i,a.cut,a.knownThrough,()⟩

theorem joint : JointlyRealizable (model I P) := by
  rintro a ⟨date,_,run,_,post,_⟩
  let h := a.history
  let b : Assessment (NovationSetoff.History P) Unit := ⟨sequence h,a.cut,a.knownThrough,()⟩
  obtain ⟨seq,w⟩ := NovationSetoff.joint b ⟨date,⟨h.changed,run,rfl⟩,h.ledger,post⟩
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have eq : seq.changed = h.changed := Except.ok.inj (ok.1.symm.trans run)
  have ledger : seq.ledger = h.ledger := by
    have q := ok.2.2.2.2.2.1
    rw [eq] at q
    exact Except.ok.inj (q.symm.trans post)
  have casesAt (i : I) := SuretyConsistency.surety_realizable (review a i)
    (by change a.knownThrough.before a.cut = false; rw [date]; simp [Moment.before])
  let awards := fun i => if (continued h i).isSome then some (casesAt i).choose else none
  refine ⟨⟨seq,h.balance,awards⟩,(Family.witness_iff ..).mpr ⟨⟨ok,eq,ledger,rfl,?_⟩,?_⟩⟩
  · intro i
    change (awards i).isSome = (continued h i).isSome
    dsimp only [awards]
    cases (continued h i).isSome <;> rfl
  · rintro (v | ⟨i,s⟩) active
    · exact all v active
    · change (continued h i).isSome = true at active
      change Composition.Witness SuretyConsistency.model (review a i)
        (readAward seq.changed.deed.debtor (awards i))
      simp only [awards,active,if_true]
      exact (casesAt i).choose_spec

theorem registry_joint : JointlyRealizable
    (Family.model (applications I P).atParagraph domain possible) :=
  ((applications I P).joint_iff domain possible).mpr joint

theorem award_witness (a : Assessment (History I P) Unit) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (i : I) (x)
    (got : o.awards i = some x) :
    Composition.Witness SuretyConsistency.model (review a i) x := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have active := (ok.2.2.2.2 i).symm
  rw [got] at active
  have v := all (.inr (i,.six)) active
  change Composition.Witness SuretyConsistency.model (review a i)
    (readAward o.sequence.changed.deed.debtor (o.awards i)) at v
  rw [got] at v
  exact v

theorem transfer (r : Novation.Result P) (t : Terms String P) (u)
    (hit : r.suretyTerms t = some u) :
    u = {t with scope := .specified r.deed.replacement.target.duty} := by
  simp [Novation.Result.suretyTerms,bind,Option.bind] at hit
  split at hit
  · contradiction
  · dsimp only at hit
    split at hit <;> first | contradiction | exact (Option.some.inj hit).symm

/-- Взыскание ограничено остатком долга после зачёта и неиспользованной
частью старого лимита. Поступления учитываются по номеру поручительства. -/
theorem bounds (a : Assessment (History I P) Unit) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (i : I) (x)
    (got : o.awards i = some x) (n) (amount : x.result = .ok n) :
    n ≤ o.balance ∧
    (o.sequence.ledger.asOf.before a.history.deed.replacement.firstLate = true → n = 0) ∧
    ∀ cap, (a.history.prior i).totalPaymentLimit = some cap →
      n ≤ cap - received a.history.receipts a.cut.day (fun e => e.under = some (a.history.prior i).id) := by
  have ok := ((Family.witness_iff ..).mp w).1
  have v := award_witness a o w i x got
  let h := a.history
  let f := localFile h i
  have run : f.terms.amount a.cut.day [debt h i] h.receipts (h.impairment i) (some (h.hearing i)) =
      .ok n := (v.2 () ((h.hearing i).debtorPosition,(h.hearing i).contractualBan) (.amount _) rfl).trans amount
  have le : n ≤ due h := principal_bound f.terms (debt h i) _ _ _ _ _ rfl run
  refine ⟨?_,?_,?_⟩
  · rw [ok.2.2.2.1]
    exact Nat.le_trans le (by unfold due; split <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)
  · rw [ok.2.2.1]
    intro early
    exact Nat.eq_zero_of_le_zero (by simpa [due,h,early] using le)
  · intro cap limited
    have active := (ok.2.2.2.2 i).symm
    rw [got] at active
    cases hit : continued h i with
    | none =>
      change (continued h i).isSome = true at active
      rw [hit] at active
      contradiction
    | some t =>
      have eq := transfer h.changed (h.prior i) t hit
      simp only [f,localFile,hit,Option.getD,eq] at run
      exact withinAgreedLimitAtHearing {h.prior i with scope := .specified h.changed.deed.replacement.target.duty} _ _ _ _ _ _ _ limited run

theorem sequence_witness (a : Assessment (History I P) Unit) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) :
    Composition.Witness (NovationSetoff.model P)
      ⟨sequence a.history,a.cut,a.knownThrough,()⟩ o.sequence := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  exact (Family.witness_iff ..).mpr ⟨ok.1,fun v => all (.inl v)⟩

private theorem found (p : α → Bool) (xs : List α) (x : α) (hit : xs.find? p = some x) :
    x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases h : p y with
    | true =>
      simp [List.find?_cons,h] at hit
      subst y
      exact ⟨.head _,h⟩
    | false =>
      obtain ⟨mem,yes⟩ := ih (by simpa [List.find?_cons,h] using hit)
      exact ⟨.tail _ mem,yes⟩

private theorem source (r : Novation.Result P) (t : Terms String P)
    (hit : (r.suretyTerms t).isSome = true) :
    ∃ s ∈ r.carried, s.id = t.id ∧ s.method = .surety ∧ s.provider = t.surety := by
  let p := fun s : Novation.Security P => s.id == t.id && s.method == .surety && s.provider == t.surety
  cases h : r.carried.find? p with
  | none =>
    unfold Novation.Result.suretyTerms at hit
    rw [h] at hit
    contradiction
  | some s =>
    obtain ⟨mem,yes⟩ := found p _ _ h
    exact ⟨s,mem,by simpa [p,and_assoc] using yes⟩

/-- Даже для нулевого результата применённого поручительства третьего лица
нужен документ, связанный с обоими долгами и тем же обеспечителем. -/
theorem supported (a : Assessment (History I P) Unit) (valid : domain a) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (i : I) (x)
    (got : o.awards i = some x) (third : (a.history.prior i).surety ≠ a.history.deed.debtor) :
    let h := a.history
    ∃ s ∈ h.deed.securities.eraseDups, s.id = (h.prior i).id ∧ s.method = .surety ∧
      s.provider = (h.prior i).surety ∧ s.retainedByParties = true ∧
      ∃ v ∈ h.deed.consents, v.instrument = s.id ∧ v.oldDebt = s.forDebt ∧
        v.newDebt = h.deed.replacement.target ∧ v.provider = s.provider ∧
        h.deed.signed.before v.effective = false ∧ v.expresslyAgreed.atTime a.knownThrough = some true := by
  intro h
  have ok := ((Family.witness_iff ..).mp w).1
  have active := (ok.2.2.2.2 i).symm
  rw [got] at active
  obtain ⟨s,mem,id,method,provider⟩ := source h.changed (h.prior i) active
  have changed : o.sequence.changed = h.changed := ok.2.1
  rw [← changed] at mem
  have replaced : o.sequence.changed.status = .replaced := by rw [changed]; exact valid.2.2.2.1
  have other : s.provider ≠ h.deed.debtor := by rw [provider]; exact third
  obtain ⟨member,rest⟩ := (NovationSetoff.carried_iff _ _ (sequence_witness a o w) replaced s other).mp mem
  exact ⟨s,member,id,method,provider,rest⟩

theorem same_awards (a : Assessment (History I P) Unit) (valid : domain a) (o q : Outcome I P)
    (w : Composition.Witness (model I P) a o) (v : Composition.Witness (model I P) a q) :
    o.awards = q.awards := by
  funext i
  have eq := (((Family.witness_iff ..).mp w).1.2.2.2.2 i).trans
    (((Family.witness_iff ..).mp v).1.2.2.2.2 i).symm
  cases l : o.awards i <;> cases r : q.awards i <;> rw [l,r] at eq <;> try contradiction
  · congr 1
    have unique := Determined.covered_exact ⟨.security,5⟩
      (List.mem_filter.mpr ⟨ParagraphReview.covers _,rfl⟩)
    exact unique ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩ (review a i)
      (by change a.knownThrough.before a.cut = false; rw [valid.1]; simp [Moment.before]) _ _
      (award_witness a o w i _ l) (award_witness a q v i _ r)

/-- Входной файл не содержит ни промежуточной книги, ни рассчитанного остатка. -/
def calculate (f : File I P) (t : Moment) : Except (Damages.Issue String) (History I P) := do
  let r ← f.deed.apply f.base t t
  if r.status != .replaced then throw .scope
  let .money _ := f.deed.replacement.terms.subject | throw .scope
  let l ← Setoff.evaluate r.book f.notices t
  let b ← l.remaining f.deed.replacement.target t
  return ⟨f,r,l,b⟩

theorem calculated (f : File I P) (t : Moment) (h : History I P) :
    calculate f t = .ok h ↔ h.toFile = f ∧ domain ⟨h,t,t,()⟩ := by
  constructor
  · intro run
    cases change : f.deed.apply f.base t t with
    | error e => simp [calculate,change,bind,Except.bind] at run
    | ok r =>
      by_cases ok : r.status = .replaced
      · cases cash : f.deed.replacement.terms.subject <;>
          simp [calculate,change,ok,cash,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at run
        cases posted : Setoff.evaluate r.book f.notices t with
        | error e => simp [posted] at run
        | ok l =>
          cases bal : l.remaining f.deed.replacement.target t with
          | error e => simp [posted,bal] at run
          | ok n =>
            simp [posted,bal] at run
            subst h
            exact ⟨rfl,rfl,⟨_,cash⟩,change,ok,posted,bal⟩
      · simp [calculate,change,ok,bind,Except.bind,throw,MonadExceptOf.throw] at run
  · rintro ⟨rfl,_,⟨u,cash⟩,change,ok,posted,bal⟩
    dsimp only at cash change ok posted bal
    simp [calculate,change,ok,cash,posted,bal,bind,Except.bind,pure,Except.pure]

def decision (h : History I P) (i : I) : Option (Except Issue Nat) :=
  let f := localFile h i
  if (continued h i).isSome then
    some (f.terms.amount h.ledger.asOf.day f.debts f.receipts f.loss (some f.hearing))
  else none

theorem decision_exact (a : Assessment (History I P) Unit) (valid : domain a) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (i : I) :
    (o.awards i).map (·.result) = decision a.history i := by
  have ok := ((Family.witness_iff ..).mp w).1
  have eq := (ok.2.2.2.2 i).symm
  have stamp := Setoff.evaluate_dated _ _ _ _ valid.2.2.2.2.1
  cases got : o.awards i with
  | none =>
    rw [got] at eq
    simp [decision,eq]
  | some x =>
    rw [got] at eq
    have v := award_witness a o w i x got
    change (continued a.history i).isSome = true at eq
    simp only [decision,eq,if_true,Option.map,stamp,← valid.1]
    exact congrArg some (v.2 () ((a.history.hearing i).debtorPosition,
      (a.history.hearing i).contractualBan) (.amount _) rfl).symm

theorem from_file (f : File I P) (t : Moment) (h : History I P) (run : calculate f t = .ok h) :
    let a : Assessment (History I P) Unit := ⟨h,t,t,()⟩
    ∃ o, Composition.Witness (Family.model (applications I P).atParagraph domain possible) a o ∧
      ∀ i, (o.awards i).map (·.result) = decision h i := by
  intro a
  have valid := ((calculated f t h).mp run).2
  obtain ⟨o,w⟩ := joint a valid
  exact ⟨o,((applications I P).witness_iff domain possible a o).mpr w,decision_exact a valid o w⟩

end Obligations.Audit.NovationSurety

namespace Obligations.Audit.NovationSurety.Example
open Surety NovationSetoff.Example

-- Выплата 10 по старому долгу проведена в графике и под тем же номером
-- поручительства. После новации она расходует лимит, но не вычитается вновь из 90.
private def paid := {base with duties := base.duties.map fun (d : Discharge.Duty String String) =>
  if d.target.duty = "плата" then
    {d with case := {d.case with schedule := {d.case.schedule with paid := [⟨day 8,10⟩]}}}
  else d}

def file (cap : Nat) : File Unit String := {
  base := paid, deed := deed, notices := [notice],
  prior := fun _ => {
    id := "П",debtor := "А",creditor := "Б",surety := "В",
    formation := .writtenAgreement,scope := .specified "плата",effectiveFrom := 1,
    totalPaymentLimit := some cap},
  receipts := [⟨"плата",8,.principal,10,some "П"⟩],
  hearing := fun _ => {secured := "заём"},demand := fun _ => {},impairment := fun _ => none}

private def test (f : File Unit String) (atDay := 20) :=
  (calculate f (day atDay)).map fun h =>
    (h.changed.ended.map Prod.snd,h.ledger.applied notice.id,h.balance,decision h ())

example : test (file 80) = .ok ([90],40,50,some (.ok 50)) := by rfl
example : test (file 40) = .ok ([90],40,50,some (.ok 30)) := by rfl
example : test (file 10) = .ok ([90],40,50,some (.ok 0)) := by rfl
example : test (file 80) 11 = .ok ([90],0,90,some (.ok 0)) := by rfl
example : test {file 80 with deed := {deed with consents := []}} = .ok ([90],40,50,none) := by rfl
example : test {file 80 with deed := {deed with
    consents := deed.consents.map
      (fun c => {c with expresslyAgreed := .pending})}} = .error (.factNeeded "П") := by rfl
end Obligations.Audit.NovationSurety.Example
