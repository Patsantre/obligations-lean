import Audit.AssumedSetoffFamily

namespace Obligations.Audit.AssumedSetoffLimitation
open Consistency Setoff AssumedSetoffFamily

variable [DecidableEq P] [DecidableEq I]

def expired (a : Assessment (History P I) Unit) :=
  a.history.second.active.limitationExpired.atTime a.knownThrough = some true

private def limitPart (P I : Type) [DecidableEq P] : Family.Part (History P I) Unit (Outcome P) :=
  {Family.part (SetoffAmountConsistency.barredModel P)
    ⟨fun h => (sourceBook h.agreement.book [h.agreement.notice.id],h.second),id⟩
    (fun o => o.batch.entries) with applies := expired}

def parts (P I : Type) [DecidableEq P] [DecidableEq I] :
    Option View → Family.Part (History P I) Unit (Outcome P)
  | some v => AssumedSetoffFamily.parts P I v
  | none => limitPart P I

def model (P I : Type) [DecidableEq P] [DecidableEq I] :=
  Family.model (parts P I) domain common

theorem registered (v : Option View) : Paragraphs.Specializes ((parts P I v).localModel)
    (Paragraphs.entry (v.map paragraph |>.getD ⟨.termination,4⟩)).statement := by
  cases v with
  | some v => exact AssumedSetoffFamily.registered v
  | none => repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

private theorem expired_run (a : Assessment (History P I) Unit) (ex : expired a) :
    let h := a.history
    ∃ r, evaluate (sourceBook h.agreement.book [h.agreement.notice.id]) [h.second] a.knownThrough = .ok r ∧
      r.entries = [] := by
  let h := a.history
  let clean := sourceBook h.agreement.book [h.agreement.notice.id]
  have noEntries := barredNotice clean h.second a.knownThrough (activeLimitationBars _ _ ex)
  cases run : evaluate clean [h.second] a.knownThrough with
  | error e => simp [run,Except.map] at noEntries
  | ok r => exact ⟨r,run,by simpa [run,Except.map] using noEntries⟩

theorem extension (a : Assessment (History P I) Unit) (valid : domain a) (o : Outcome P) :
    Composition.Witness (model P I) a o ↔ Composition.Witness (AssumedSetoffFamily.model P I) a o := by
  constructor
  · intro w
    obtain ⟨c,localW⟩ := (Family.witness_iff ..).mp w
    exact (Family.witness_iff ..).mpr ⟨c,fun v => localW (some v)⟩
  · intro w
    obtain ⟨c,localW⟩ := (Family.witness_iff ..).mp w
    refine (Family.witness_iff ..).mpr ⟨c,?_⟩
    intro v applies
    cases v with
    | some v => exact localW v applies
    | none =>
      let h := a.history.agreement
      obtain ⟨base,ids,_⟩ := valid
      obtain ⟨legal,_,owner,_,passive⟩ := base.2
      have old := legal.2.2.2.2
      change h.defence.counter.creditor = h.defence.file.agreement.ref.original at old
      change h.notice.active.target.creditor = h.defence.counter.creditor at owner
      change h.notice.passive.target = _ at passive
      have diff : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor := by
        rw [owner,old,passive]
        exact legal.2.2.2.1
      have f := (barred_with_other h.book h.notice a.history.second a.knownThrough
        (AssumedForeignSetoff.parties_barred _ _ diff) ids).1
      obtain ⟨r,ran,empty⟩ := expired_run a applies
      have same := Except.ok.inj ((f.trans ran).symm.trans (c.2.2.2.2 _ (.head _)))
      obtain ⟨xs,wx⟩ := SetoffAmountConsistency.barred_realizable ((limitPart P I).inputs a) applies
      have zero : xs = [] := wx.1
      have eq : o.batch.entries = xs := same ▸ empty.trans zero.symm
      change Composition.Witness _ _ o.batch.entries
      rw [eq]
      exact wx

theorem unique_outcome (a : Assessment (History P I) Unit) (valid : domain a) :
    ∃ o, Composition.Witness (model P I) a o ∧
      ∀ q, Composition.Witness (model P I) a q → q = o := by
  obtain ⟨o,w,unique⟩ := AssumedSetoffFamily.unique_outcome a valid
  exact ⟨o,(extension a valid o).mpr w,fun q h => unique q ((extension a valid q).mp h)⟩

/-- В ветви истёкшей давности успех второго пересчёта следует из
документов. Итоговая книга при обеих очередностях сохраняет строки исходной
книги после удаления проводок по двум заявлениям. -/
theorem expired_book (a : Assessment (History P I) Unit)
    (transfer : (AssumedForeignSetoff.agreementCase P I).admissible
      ⟨a.history.agreement,a.cut,a.knownThrough,()⟩)
    (ids : a.history.agreement.notice.id ≠ a.history.second.id) (ex : expired a) :
    ∃ o, Composition.Witness (model P I) a o ∧ o.batch.entries = [] ∧
      o.batch.book = (sourceBook a.history.agreement.book
        [a.history.agreement.notice.id,a.history.second.id]).throughDate a.knownThrough ∧
      ∀ q, Composition.Witness (model P I) a q → q = o := by
  obtain ⟨r,ran,_⟩ := expired_run a ex
  obtain ⟨o,w,unique⟩ := unique_outcome a ⟨transfer,ids,r,ran⟩
  obtain ⟨c,localW⟩ := (Family.witness_iff ..).mp w
  have empty : o.batch.entries = [] := (localW none ex).1
  let h := a.history.agreement
  let n := a.history.second
  have run : evaluate h.book [h.notice,n] a.knownThrough = .ok o.batch := c.2.2.2.2 _ (.head _)
  have pairs := evaluate_paired _ _ _ _ run
  have distinct : n ≠ h.notice := fun eq => ids (congrArg Notice.id eq.symm)
  have neq : (n == h.notice) = false := by simpa using distinct
  change PairedRecords _ _ o.batch.entries.reverse at pairs
  simp only [empty,List.reverse_nil] at pairs
  have records : o.batch.book.records = (sourceBook h.book [h.notice.id,n.id]).records := by
    have initial {xs ys : List (Discharge.Record String P)} (p : PairedRecords xs ys []) : ys = xs := by
      cases p
      rfl
    simpa [List.eraseDups,List.eraseDups.loop,List.elem,neq] using initial pairs
  exact ⟨o,w,empty,(evaluate_preserves_book _ _ _ _ run).trans
    (by change _ = (sourceBook h.book [h.notice.id,n.id]).throughDate a.knownThrough
        rw [records]
        rfl),unique⟩

end Obligations.Audit.AssumedSetoffLimitation
