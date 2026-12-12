import Audit.NovationSurety

namespace Obligations.Audit.NovationProceeds
open Consistency Surety

/-- Последовательность на одном срезе. За расчётом требования к поручителю
следуют его фактическая выплата и раздел чистой выручки от общего залога.
Эта выплата не входит в журнал предшествующего расчёта. -/
structure History (I P : Type) where
  file : NovationSurety.History I P
  payer : I
  paid : Nat
  pledge : Novation.Security P
  available : Nat

structure Outcome (I P : Type) where
  before : NovationSurety.Outcome I P
  split : Option Distribution

variable {I P : Type} [DecidableEq P]

def initial (a : Assessment (History I P) Priority) : Assessment (NovationSurety.History I P) Unit :=
  ⟨a.history.file,a.cut,a.knownThrough,()⟩

def proceeds (h : History I P) : SuretyConsistency.ProceedsHistory :=
  ⟨⟨h.file.balance - h.paid,h.paid⟩,h.available,h.file.ledger.asOf.day⟩

def domain (a : Assessment (History I P) Priority) :=
  let h := a.history
  NovationSurety.domain (initial a) ∧ h.pledge ∈ h.file.changed.carried ∧
  h.pledge.method = .pledge ∧ 0 < h.paid ∧
  ∃ n, NovationSurety.decision h.file h.payer = some (.ok n) ∧ h.paid ≤ n

def possible (a : Assessment (History I P) Priority) (o : Outcome I P) :=
  let h := a.history
  NovationSurety.possible (initial a) o.before ∧
  (proceeds h).balances.originalCreditor + (proceeds h).balances.surety = o.before.balance ∧
  ∃ x n, o.before.awards h.payer = some x ∧ x.result = .ok n ∧ h.paid ≤ n

abbrev View (I P : Type) := Option (NovationSurety.View I P)

def parts (I P : Type) [DecidableEq P] : View I P → Family.Part (History I P) Priority (Outcome I P)
  | none => Family.part SuretyConsistency.proceedsModel ⟨proceeds,id⟩ (·.split)
  | some v =>
    let part := NovationSurety.parts I P v
    {Family.part part.localModel ⟨fun h => part.inputs.facts h.file,fun _ => part.inputs.reading ()⟩
      (fun o => part.outcome o.before) with applies := fun a => part.applies (initial a)}

def paragraph : View I P → Paragraphs.Paragraph
  | none => ⟨.security,9⟩
  | some v => NovationSurety.paragraph v

def applications (I P : Type) [DecidableEq P] :
    ParagraphSources.Applications (View I P) (History I P) Priority (Outcome I P) :=
  ⟨paragraph,parts I P,by
    intro v
    cases v with
    | none => exact .direct
    | some v => exact NovationSurety.registered v⟩

def model (I P : Type) [DecidableEq P] := Family.model (parts I P) domain possible

theorem joint : JointlyRealizable (model I P) := by
  rintro a ⟨valid,_,_,_,n,amount,paid⟩
  let h := a.history
  obtain ⟨o,w⟩ := NovationSurety.joint (initial a) valid
  have eq := (NovationSurety.decision_exact (initial a) valid o w h.payer).trans amount
  cases got : o.awards h.payer with
  | none => rw [got] at eq; contradiction
  | some x =>
    rw [got] at eq
    have result : x.result = .ok n := Option.some.inj eq
    have bound := Nat.le_trans paid (NovationSurety.bounds _ _ w h.payer x got n result).1
    have ok := ((Family.witness_iff ..).mp w).1
    have date : a.cut = a.knownThrough := valid.1
    have stamp : h.file.ledger.asOf = a.knownThrough := Setoff.evaluate_dated _ _ _ _ valid.2.2.2.2.1
    have allowed : SuretyConsistency.proceedsModel.admissible ((parts I P none).inputs a) := by
      change a.knownThrough.before a.cut = false ∧ h.file.ledger.asOf.day ≤ a.cut.day
      simp [stamp,date,Moment.before]
    obtain ⟨d,v⟩ := SuretyConsistency.proceeds_realizable _ allowed
    refine ⟨⟨o,d⟩,(Family.witness_iff ..).mpr ⟨⟨ok,?_,x,n,got,result,paid⟩,?_⟩⟩
    · change h.file.balance - h.paid + h.paid = o.balance
      have b : o.balance = h.file.balance := ok.2.2.2.1
      rw [b] at bound ⊢
      exact Nat.sub_add_cancel bound
    · intro view
      cases view with
      | none => exact fun _ => v
      | some i => exact ((Family.witness_iff ..).mp w).2 i

theorem registry_joint : JointlyRealizable
    (Family.model (applications I P).atParagraph domain possible) :=
  ((applications I P).joint_iff domain possible).mpr joint

theorem conserves (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (d) (done : o.split = some d) :
    d.toCreditor + d.toSurety + d.surplus = a.history.available ∧
    d.toCreditor + d.toSurety + d.remaining.originalCreditor + d.remaining.surety = o.before.balance ∧
    d.toSurety + d.remaining.surety = a.history.paid := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  have legal := (all none trivial).1
  change SuretyConsistency.proceedsModel.possible ((parts I P none).inputs a) o.split at legal
  rw [done] at legal
  refine ⟨legal.1,?_,legal.2.2.1⟩
  have l : d.toCreditor + d.remaining.originalCreditor = (proceeds a.history).balances.originalCreditor := legal.2.1
  have r : d.toSurety + d.remaining.surety = (proceeds a.history).balances.surety := legal.2.2.1
  rw [← ok.2.1,← l,← r]
  omega

theorem original_first (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (primary : a.reading = .originalFirst) :
    ∃ d, o.split = some d ∧ (0 < d.toSurety → d.remaining.originalCreditor = 0) := by
  obtain ⟨d,run,first⟩ := SuretyConsistency.original_first_pays (proceeds a.history)
  have atCut : (proceeds a.history).balances.distribute a.history.available a.reading = .ok d := by
    rw [primary]; exact run
  exact ⟨d,(((Family.witness_iff ..).mp w).2 none trivial).2 () () (.posted d) atCut,first⟩

end Obligations.Audit.NovationProceeds

namespace Obligations.Audit.NovationProceeds.Example
open Surety Consistency NovationSetoff.Example

private def pledge : Novation.Security String :=
  ⟨"З",.pledge,{notice.passive.target with duty := "плата"},"А",true,.whole⟩

private def documents := {NovationSurety.Example.file 40 with
  deed := {deed with securities := pledge :: deed.securities}}

private def result := NovationSurety.calculate documents (day 20)

private def row : NovationSurety.History Unit String :=
  result.toOption.get (by rfl)

private def sample (p : Priority) : Assessment (History Unit String) Priority :=
  ⟨⟨row,(),30,pledge,35⟩,day 20,day 20,p⟩

theorem admissible (p : Priority) : domain (sample p) := by
  have computed : NovationSurety.calculate documents (day 20) = .ok row := by rfl
  exact ⟨((NovationSurety.calculated _ _ _).mp computed).2,.head _,rfl,show 0 < 30 by decide,30,rfl,Nat.le_refl _⟩

theorem actual (p : Priority) : ∃ o, Composition.Witness (model Unit String) (sample p) o :=
  joint (sample p) (admissible p)

-- Из остатка 50 поручитель заплатил 30. Выручка 35 распределяется отдельно.
example (o) (w : Composition.Witness (model Unit String) (sample .originalFirst) o) :
    o.split = some ⟨20,15,0,⟨0,15⟩⟩ :=
  (((Family.witness_iff ..).mp w).2 none trivial).2 () () (.posted _) rfl

-- Отдельная трактовка при установленном соглашении о доле выручки.
example (o) (w : Composition.Witness (model Unit String) (sample (.agreed 25)) o) :
    o.split = some ⟨10,25,0,⟨10,5⟩⟩ :=
  (((Family.witness_iff ..).mp w).2 none trivial).2 () () (.posted _) rfl
end Obligations.Audit.NovationProceeds.Example
