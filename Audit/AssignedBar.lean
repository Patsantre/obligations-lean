import Audit.ParagraphSources

namespace Obligations.Audit.AssignedBar
open Consistency Composition AssignedSetoff
variable {P I : Type} [DecidableEq P] [DecidableEq I]

structure Facts (P I : Type) where
  price : ClaimTransfer.Denominated P I
  other : Discharge.Book String P
  basis : Basis P
  notice : Setoff.Notice P
  awareness : List (ClaimTransfer.Defences.Awareness String P)

abbrev Mode := Reading × EarlyScope
abbrev Input (P I : Type) := Assessment (Facts P I) Mode

def delivered (a : Input P I) :=
  a.history.notice.delivered = some a.cut ∧ a.knownThrough = a.cut

def produced (a : Input P I) (o : Result P) :=
  let f := a.history
  assessOn f.price f.other f.basis f.notice a.reading.1 f.awareness a.reading.2 = .ok (some o)

def domain (a : Input P I) := delivered a ∧ ∃ o, produced a o

/-- Книга встречных требований на дату проверки. Фактические записи
обеих сторон зачёта берутся из специального расчёта. -/
def projection (b : Discharge.Book String P) (cut : Surety.Moment) (o : Result P) :
    Setoff.Result P :=
  ⟨cut,{b.throughDate cut with records := o.ledger.book.records},o.ledger.entries⟩

inductive Use (P : Type) where
  | posting (b : Discharge.Book String P) (cut : Surety.Moment)
  | bar
  | amount (r : Result P)

def number : Use P → Paragraphs.Paragraph
  | .posting .. => ⟨.termination,3⟩
  | .bar => ⟨.termination,4⟩
  | .amount _ => ⟨.termination,5⟩

def parts : Use P → Family.Part (Facts P I) Mode (Result P)
  | .posting b cut =>
    {Family.part (SetoffPostingConsistency.model P)
      ⟨fun f => (b,[f.notice]),fun _ => ()⟩ (projection b cut) with
      applies := fun a => b = a.history.other ∧ cut = a.knownThrough ∧
        a.history.notice.active.limitationExpired.atTime a.knownThrough = some true}
  | .bar =>
    {Family.part (SetoffAmountConsistency.barredModel P)
      ⟨fun f => (f.other,f.notice),fun _ => ()⟩ (fun o : Result P => o.ledger.entries) with
      applies := fun a => a.history.notice.active.limitationExpired.atTime a.knownThrough = some true}
  | .amount r =>
    {Family.part (SetoffAmountConsistency.model P)
      ⟨fun _ => r,fun _ => ()⟩ (fun o : Result P => (o.applied,o.holderRemaining)) with
      applies := fun a => produced a r}

def uses : ParagraphSources.Applications (Use P) (Facts P I) Mode (Result P) where
  number := number
  part := parts
  registered i := by
    cases i with
    | posting => exact .typeArg P (.arg inferInstance .direct)
    | bar => exact .typeArg P (.arg inferInstance .direct)
    | amount => exact .typeArg P .direct

def model (P I : Type) [DecidableEq P] [DecidableEq I] :=
  Family.model (uses (P := P) (I := I)).atParagraph domain produced

variable (a : Input P I) (o : Result P)

theorem barred (date : delivered a) (run : produced a o)
    (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true) :
    o.ledger.entries = [] := by
  rw [date.2] at expired
  exact (assessed_details a.history.price a.history.other a.history.basis a.history.notice a.reading.1 a.history.awareness a.reading.2
    o run).2 a.cut date.1 |>.1 expired

theorem paired (run : produced a o) :
    o.ledger.PairedToSource a.history.other [a.history.notice] := by
  obtain ⟨chain,ok⟩ := assessed_details a.history.price a.history.other a.history.basis a.history.notice
    a.reading.1 a.history.awareness a.reading.2 o run
  obtain ⟨cut,_,delivery,_⟩ := chain
  exact (ok cut delivery).2

theorem volume (run : produced a o) :
    SetoffPostingConsistency.volume a.history.notice.id o.ledger.book.records =
      2 * o.ledger.applied a.history.notice.id := by
  exact SetoffPostingConsistency.public_volume _ _ _ (paired a o run) _ (List.Mem.head _)

theorem noReuse (run : produced a o) (m : Setoff.Match) (mem : m ∈ o.ledger.entries) :
    SetoffPostingConsistency.UnitsExcluded o.ledger m :=
  SetoffPostingConsistency.paired_units_excluded _ _ _ (paired a o run) m mem

theorem barred_book (date : delivered a) (run : produced a o)
    (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true) :
    SetoffPostingConsistency.volume a.history.notice.id o.ledger.book.records = 0 := by
  rw [volume a o run]
  simp [Setoff.Result.applied,barred a o date run expired]

private theorem suffix {base rows : List (Discharge.Record String P)} {ms : List Setoff.Match}
    (pairs : Setoff.PairedRecords base rows ms) :
    ∃ extra, rows = extra ++ base ∧ extra.length = 2 * ms.length := by
  induction pairs with
  | initial => exact ⟨[],rfl,rfl⟩
  | post _ m active passive key known _ ih =>
    obtain ⟨extra,h,len⟩ := ih
    refine ⟨⟨active,key,m.effective,.part m.activePart,.decided true known,.setoff m.declaration⟩ ::
      ⟨passive,key,m.effective,.part m.passivePart,.decided true known,.setoff m.declaration⟩ ::
      extra,by rw [h]; rfl,?_⟩
    simp [len,Nat.mul_add]

def prior (f : Facts P I) := (Setoff.sourceBook f.other [f.notice.id]).records

/-- Все записи, кроме старых проводок того же заявления, сохраняются
в исходном порядке. На каждое сопоставление добавляются ровно две строки. -/
theorem records (run : produced a o) :
    ∃ extra, o.ledger.book.records = extra ++ prior a.history ∧
      extra.length = 2 * o.ledger.entries.length := by
  obtain ⟨extra,rows,len⟩ := suffix (paired a o run)
  exact ⟨extra,rows,by simpa using len⟩

theorem barred_records (date : delivered a) (run : produced a o)
    (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true) :
    o.ledger.book.records = prior a.history := by
  obtain ⟨extra,rows,len⟩ := records a o run
  rw [barred a o date run expired] at len
  cases extra with
  | nil => exact rows
  | cons => simp at len

/-- При истечении давности общий расчёт § 4 на исходной встречной
книге и специальный расчёт § 6 дают один журнал и одни записи. -/
theorem posting (date : delivered a) (run : produced a o)
    (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true) :
    Setoff.evaluate a.history.other [a.history.notice] a.knownThrough =
      .ok (projection a.history.other a.knownThrough o) := by
  have ban := Setoff.activeLimitationBars _ _ expired
  have none := Setoff.barredNotice a.history.other _ _ ban
  cases h : Setoff.evaluate a.history.other [a.history.notice] a.knownThrough with
  | error e => simp [h,Except.map] at none
  | ok r =>
    have empty : r.entries = [] := by simpa [h,Except.map] using none
    have old := Setoff.evaluate_paired _ _ _ _ h
    obtain ⟨xs,rows,len⟩ := suffix old
    have clean : r.book.records = prior a.history := by
      cases xs with
      | nil => exact rows
      | cons => simp [empty] at len
    have seen := Setoff.evaluate_dated _ _ _ _ h
    have book := Setoff.evaluate_preserves_book _ _ _ _ h
    rw [clean] at book
    unfold projection
    rw [barred_records a o date run expired,barred a o date run expired,← book,← empty,← seen]

theorem witness (date : delivered a) :
    Witness (model P I) a o ↔ produced a o := by
  rw [model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  refine ⟨And.left,fun run => ⟨run,?_⟩⟩
  intro i active
  cases i with
  | posting b cut =>
    obtain ⟨rfl,rfl,expired⟩ := (show b = a.history.other ∧ cut = a.knownThrough ∧
      a.history.notice.active.limitationExpired.atTime a.knownThrough = some true from active)
    exact SetoffPostingConsistency.posting_witness
      ⟨(a.history.other,[a.history.notice]),a.cut,a.knownThrough,()⟩ (posting a o date run expired)
  | bar =>
    obtain ⟨rows,w⟩ := SetoffAmountConsistency.barred_realizable
      (⟨(a.history.other,a.history.notice),a.cut,a.knownThrough,()⟩ : Assessment _ Unit) active
    have same : rows = o.ledger.entries :=
      (show rows = [] from w.1).trans (barred a o date run active).symm
    subst rows
    exact w
  | amount r =>
    have other : produced a r := active
    have eq := Option.some.inj (Except.ok.inj (other.symm.trans run))
    subst r
    obtain ⟨⟨amt,left⟩,w⟩ := SetoffAmountConsistency.assignment_realizable
      (⟨o,a.cut,a.knownThrough,()⟩ : Assessment _ Unit) trivial
    have amount : amt = o.applied := w.1.1
    have rest : left = o.holderRemaining := (w.2 () () (.leftWithHolder _) rfl).symm
    subst amt left
    exact w

theorem realizable : JointlyRealizable (model P I) := by
  rintro a ⟨date,o,run⟩
  exact ⟨o,(witness a o date).mpr run⟩

theorem unique (date : delivered a) (x y : Result P)
    (one : Witness (model P I) a x) (two : Witness (model P I) a y) : x = y := by
  have first := (witness a x date).mp one
  have second := (witness a y date).mp two
  exact Option.some.inj (Except.ok.inj (first.symm.trans second))

end Obligations.Audit.AssignedBar
