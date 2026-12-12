import Audit.ParagraphSources
import Audit.FamilyComposition

namespace Obligations.Audit.NovationSetoff
open Consistency Setoff

/-- Реконструкция последовательной обработки. Промежуточная книга сверяется
с результатом применения соглашения, включая ключи и объёмы долгов. -/
structure History (P : Type) where
  original : Discharge.Book String P
  deed : Novation.Deed P
  afterDeed : Discharge.Book String P
  notices : List (Notice P)

structure Outcome (P : Type) where
  changed : Novation.Result P
  ledger : Result P
  answer : Novation.Security P → Except (Damages.Issue String) Bool

variable {P : Type} [DecidableEq P]

def domain (a : Assessment (History P) Unit) :=
  let h := a.history
  a.cut = a.knownThrough ∧
  (∃ r, h.deed.apply h.original a.cut a.knownThrough = .ok r ∧ r.book = h.afterDeed) ∧
  ∃ l, evaluate h.afterDeed h.notices a.knownThrough = .ok l

def possible (a : Assessment (History P) Unit) (o : Outcome P) :=
  let h := a.history
  h.deed.apply h.original a.cut a.knownThrough = .ok o.changed ∧
  o.changed.book = h.afterDeed ∧ o.changed.deed = h.deed ∧
  o.changed.cut = a.cut ∧ o.changed.asOf = a.knownThrough ∧
  evaluate o.changed.book h.notices a.knownThrough = .ok o.ledger ∧
  o.ledger.asOf = o.changed.asOf ∧
  (o.changed.status = .replaced → ∀ s, s ∈ o.changed.carried ↔
    s ∈ h.deed.securities.eraseDups ∧ o.answer s = .ok true)

inductive View (P : Type) where | consent | posting | limitation (n : Notice P)

def parts (P : Type) [DecidableEq P] : View (P := P) → Family.Part (History P) Unit (Outcome P)
  | .consent => Family.part (NovationConsentConsistency.model P)
      ⟨fun h => h.deed,id⟩ (·.answer)
  | .posting => Family.part (SetoffPostingConsistency.model P)
      ⟨fun h => (h.afterDeed,h.notices),id⟩ (·.ledger)
  | .limitation n =>
    {Family.part (SetoffAmountConsistency.barredModel P)
      ⟨fun h : History P => (h.afterDeed,n),id⟩ (fun o : Outcome P => o.ledger.entries) with
      applies := fun a => a.history.notices = [n] ∧
        n.active.limitationExpired.atTime a.knownThrough = some true}

def paragraph : View (P := P) → Paragraphs.Paragraph
  | .consent => ⟨.termination,7⟩
  | .posting => ⟨.termination,3⟩
  | .limitation _ => ⟨.termination,4⟩

theorem registered (v : View (P := P)) :
    Paragraphs.Specializes (parts P v).localModel (Paragraphs.entry (paragraph v)).statement := by
  cases v <;> repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

def model (P : Type) [DecidableEq P] := Family.model (parts P) domain possible

theorem joint : JointlyRealizable (model P) := by
  rintro a ⟨_,⟨r,run,book⟩,l,posted⟩
  let h := a.history
  let reply := fun s => h.deed.continues s a.knownThrough
  obtain ⟨deed,cut,seen,carry⟩ := h.deed.apply_certified _ _ _ r run
  have fromBook : evaluate r.book h.notices a.knownThrough = .ok l := by rw [book]; exact posted
  refine ⟨⟨r,l,reply⟩,(Family.witness_iff ..).mpr ⟨?_,?_⟩⟩
  · exact ⟨run,book,deed,cut,seen,fromBook,(evaluate_dated _ _ _ _ posted).trans seen.symm,carry⟩
  intro v active
  cases v with
  | consent =>
    refine ⟨?_,fun _ _ _ d => d.2⟩
    exact fun s third => NovationConsentConsistency.third_party h.deed s a.knownThrough third
  | posting => exact SetoffPostingConsistency.posting_witness _ posted
  | limitation n =>
    obtain ⟨one,expired⟩ := active
    change a.history.notices = [n] at one
    rw [one] at posted
    obtain ⟨xs,w⟩ := SetoffAmountConsistency.barred_realizable
      ((parts P (.limitation n)).inputs a) expired
    have eq : (evaluate a.history.afterDeed [n] a.knownThrough).map Result.entries = .ok xs :=
      w.2 () () (.postings _) rfl
    rw [posted] at eq
    have e : l.entries = xs := Except.ok.inj eq
    subst xs
    exact w

/-- Согласие связано с обоими долгами и тем же обеспечителем. -/
theorem carried_iff (a : Assessment (History P) Unit) (o : Outcome P)
    (w : Composition.Witness (model P) a o) (replaced : o.changed.status = .replaced)
    (s : Novation.Security P) (third : s.provider ≠ a.history.deed.debtor) :
    let d := a.history.deed
    s ∈ o.changed.carried ↔ s ∈ d.securities.eraseDups ∧ s.retainedByParties = true ∧
      ∃ v ∈ d.consents, v.instrument = s.id ∧ v.oldDebt = s.forDebt ∧
        v.newDebt = d.replacement.target ∧ v.provider = s.provider ∧
        d.signed.before v.effective = false ∧ v.expresslyAgreed.atTime a.knownThrough = some true := by
  intro d
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have eq : d.continues s a.knownThrough = o.answer s :=
    (all .consent trivial).2 () s _ ⟨third,rfl⟩
  rw [ok.2.2.2.2.2.2.2 replaced s,← eq,
    NovationConsentConsistency.third_party d s _ third,
    ← NovationConsentConsistency.consent_witness d s a.knownThrough]
  cases s.retainedByParties <;> simp
  split <;> simp

theorem same_books (a : Assessment (History P) Unit) (x y : Outcome P)
    (vx : Composition.Witness (model P) a x) (vy : Composition.Witness (model P) a y) :
    x.changed = y.changed ∧ x.ledger = y.ledger := by
  have hx := ((Family.witness_iff ..).mp vx).1
  have hy := ((Family.witness_iff ..).mp vy).1
  have eq := Except.ok.inj (hx.1.symm.trans hy.1)
  have run := hx.2.2.2.2.2.1
  rw [eq] at run
  exact ⟨eq,Except.ok.inj (run.symm.trans hy.2.2.2.2.2.1)⟩

def applications (P : Type) [DecidableEq P] :
    ParagraphSources.Applications (View P) (History P) Unit (Outcome P) :=
  ⟨paragraph,parts P,registered⟩

theorem registry_joint : JointlyRealizable
    (Family.model (applications P).atParagraph domain possible) :=
  ((applications P).joint_iff domain possible).mpr joint

/-- Для одного заявления с истёкшей давностью активного требования
успех обработки зачёта следует из запрета. Отдельная гипотеза не нужна. -/
theorem expired_after_deed (d : Novation.Deed P) (base : Discharge.Book String P)
    (t : Surety.Moment) (r : Novation.Result P) (run : d.apply base t t = .ok r)
    (n : Notice P) (expired : n.active.limitationExpired.atTime t = some true) :
    let a : Assessment (History P) Unit := ⟨⟨base,d,r.book,[n]⟩,t,t,()⟩
    ∃ o, Composition.Witness (model P) a o ∧ o.changed = r ∧ o.ledger.entries = [] := by
  intro a
  have empty := barredNotice r.book n t (activeLimitationBars _ _ expired)
  cases q : evaluate r.book [n] t with
  | error e => simp [q,Except.map] at empty
  | ok l =>
    obtain ⟨o,w⟩ := joint a ⟨rfl,⟨r,run,rfl⟩,l,q⟩
    have facts := (Family.witness_iff ..).mp w
    have eq : o.changed = r := Except.ok.inj (facts.1.1.symm.trans run)
    exact ⟨o,w,eq,(facts.2 (.limitation n) ⟨rfl,expired⟩).1⟩

/-- Если у двух заявлений разные номера, запрет по первому не требует
отмены второго. В обоих порядках один исход сохраняет весь результат
пересчёта второго заявления после снятия прежних проводок первого. -/
theorem expired_pair (d : Novation.Deed P) (base : Discharge.Book String P)
    (t : Surety.Moment) (r : Novation.Result P) (run : d.apply base t t = .ok r)
    (n m : Notice P) (expired : n.active.limitationExpired.atTime t = some true)
    (diff : n.id ≠ m.id) (l : Result P)
    (other : evaluate (sourceBook r.book [n.id]) [m] t = .ok l) :
    let a := fun ns => (⟨⟨base,d,r.book,ns⟩,t,t,()⟩ : Assessment (History P) Unit)
    ∃ o, o.changed = r ∧ o.ledger = l ∧
      Composition.Witness (model P) (a [n,m]) o ∧ Composition.Witness (model P) (a [m,n]) o := by
  intro a
  obtain ⟨fwd,rev⟩ := barred_with_other r.book n m t (activeLimitationBars _ _ expired) diff
  obtain ⟨o,w⟩ := joint (a [n,m]) ⟨rfl,⟨r,run,rfl⟩,l,fwd.trans other⟩
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have eq : o.changed = r := Except.ok.inj (ok.1.symm.trans run)
  have old : evaluate o.changed.book [n,m] t = .ok o.ledger := ok.2.2.2.2.2.1
  rw [eq] at old
  have same := Except.ok.inj (old.symm.trans (fwd.trans other))
  have post := (rev.trans other).trans (congrArg Except.ok same.symm)
  refine ⟨o,eq,same,w,(Family.witness_iff ..).mpr ⟨?_,?_⟩⟩
  · have link : evaluate o.changed.book [m,n] t = .ok o.ledger := by rw [eq]; exact post
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,link,ok.2.2.2.2.2.2⟩
  intro v active
  cases v with
  | consent => exact all .consent trivial
  | posting => exact SetoffPostingConsistency.posting_witness _ post
  | limitation q =>
    have impossible : [m,n] = [q] := active.1
    cases impossible

end Obligations.Audit.NovationSetoff

namespace Obligations.Audit.NovationSetoff.Example
open Discharge Setoff
def day (d : Nat) : Surety.Moment := ⟨d,0⟩
private def yes := ClaimTransfer.Statutory.Evidence.decided true (day 1)
private def old : Target String String := ⟨"аренда","плата","А","Б"⟩
private def fresh := {old with duty := "заём"}
private def counter : Target String String := ⟨"подряд","работы","Б","А"⟩
private def duty (k : Target String String) (n : Nat) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (day 7)
  ⟨{schedule := ⟨ref,day 1,n,[⟨day 7,n⟩],[],day 40⟩},true⟩
def base : Book String String := {duties := [duty old 100,duty counter 40]}
private def guarantee : Novation.Security String := ⟨"П",.surety,old,"В",true,.whole⟩
def deed : Novation.Deed String := {
  id := "замена",signed := day 10,debtor := "А",creditor := "Б",
  originals := [⟨old,⟨.money "RUB",.lease⟩,.whole⟩],
  replacement := ⟨fresh,⟨.money "RUB",.loan⟩,90,true,day 12⟩,
  intent := .replace,debtorAssented := yes,creditorAssented := yes,form := yes,
  essentialTerms := yes,permittedByLawAndNature := yes,securities := [guarantee],
  consents := [⟨"П",old,fresh,"В",day 9,yes⟩]}
def notice : Notice String := {
  id := "зачёт",active := {target := counter,subject := .money "RUB",term := .dated [⟨day 7,40⟩]},
  passive := {target := fresh,subject := .money "RUB",term := .dated [⟨day 12,90⟩]},
  declarant := "А",recipient := "Б",delivery := .received 15}
private def test (d : Novation.Deed String) (n : Notice String) := do
  let r ← d.apply base (day 20) (day 20)
  let l ← evaluate r.book [n] (day 20)
  let x ← l.book.remaining old (day 20) l.asOf
  let y ← l.book.remaining fresh (day 20) l.asOf
  let z ← l.book.remaining counter (day 20) l.asOf
  return (r.carried.contains guarantee,l.applied n.id,x,y,z)

-- Перенос поручительства, сумма зачёта, остатки прежнего, нового и встречного долгов.
example : test deed notice = .ok (true,40,0,50,0) := by rfl
example : test {deed with consents := []} notice = .ok (false,40,0,50,0) := by rfl
example : test deed {notice with active := {notice.active with limitationExpired := yes}} =
    .ok (true,0,0,90,40) := by rfl
example : test {deed with consents := [⟨"П",old,fresh,"В",day 9,.pending⟩]} notice =
    .error (.factNeeded "П") := by rfl
end Obligations.Audit.NovationSetoff.Example
