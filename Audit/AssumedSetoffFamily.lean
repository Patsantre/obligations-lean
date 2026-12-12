import Audit.AssumedSetoffCalendar
import Audit.FamilyComposition

namespace Obligations.Audit.AssumedSetoffFamily
open Consistency DebtAssumption Setoff AssumedForeignSetoff

structure History (P I : Type) where
  agreement : AgreementFile P I
  second : Notice P

structure Outcome (P : Type) where
  decision : Decision
  defence : (Objection String P → Bool) × Nat × Nat
  first : Result P
  batch : Result P

inductive View where | transfer | defence | first | forward | reverse

def paragraph : View → Paragraphs.Paragraph
  | .transfer => ⟨.succession,11⟩
  | .defence => ⟨.succession,12⟩
  | _ => ⟨.termination,3⟩

private def notices (v : View) (h : History P I) : List (Notice P) :=
  match v with
  | .forward => [h.agreement.notice,h.second]
  | .reverse => [h.second,h.agreement.notice]
  | _ => [h.agreement.notice]

variable [DecidableEq P] [DecidableEq I]

def parts (P I : Type) [DecidableEq P] [DecidableEq I] : View → Family.Part (History P I) Unit (Outcome P)
  | .transfer => Family.part (DebtAssumptionConsistency.model String P)
      ⟨fun h => let a := h.agreement
                ⟨a.defence.file.agreement,a.defence.file.facts,a.signed,a.consent,a.advance⟩,id⟩ Outcome.decision
  | .defence => Family.part (AssumedDefenceConsistency.model String P I)
      ⟨fun h => h.agreement.defence,id⟩ Outcome.defence
  | v => Family.part (SetoffPostingConsistency.model P)
      ⟨fun h => (h.agreement.book,notices v h),id⟩ (match v with | .first => Outcome.first | _ => Outcome.batch)

theorem registered (v : View) : Paragraphs.Specializes ((parts P I v).localModel)
    (Paragraphs.entry (paragraph v)).statement := by
  cases v
  · exact registered_transfer
  · exact registered_defence
  all_goals exact registered_posting

private def dossier (a : Assessment (History P I) Unit) : Assessment (AgreementFile P I) Unit :=
  ⟨a.history.agreement,a.cut,a.knownThrough,()⟩

def domain (a : Assessment (History P I) Unit) :=
  let h := a.history.agreement
  (agreementCase P I).admissible (dossier a) ∧ h.notice.id ≠ a.history.second.id ∧
    ∃ r, evaluate (sourceBook h.book [h.notice.id]) [a.history.second] a.knownThrough = .ok r

def common (a : Assessment (History P I) Unit) (o : Outcome P) :=
  let h := a.history.agreement
  o.decision = h.defence.decision ∧ o.decision.effective = some h.defence.start ∧
    evaluate h.book [h.notice] a.knownThrough = .ok o.first ∧ o.first.entries = [] ∧
    ∀ ns ∈ [notices .forward a.history,notices .reverse a.history],
      evaluate h.book ns a.knownThrough = .ok o.batch

def model (P I : Type) [DecidableEq P] [DecidableEq I] := Family.model (parts P I) domain common

theorem jointly_realizable : JointlyRealizable (model P I) := by
  rintro a ⟨admissible,ids,r,run⟩
  let h := a.history.agreement
  obtain ⟨⟨d,x,first⟩,w⟩ := agreement_joint (dossier a) admissible
  obtain ⟨transfer,rest,eq,_,date⟩ := (Composition.witness_iff ..).mp w
  have firstRun := rest.1.2.2.1
  change evaluate h.book [h.notice] a.knownThrough = .ok first at firstRun
  have mismatch : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor := by
    obtain ⟨base,_,owner,_,passive⟩ := admissible.2
    have old := base.2.2.2.2
    change h.defence.counter.creditor = h.defence.file.agreement.ref.original at old
    change h.notice.active.target.creditor = h.defence.counter.creditor at owner
    change h.notice.passive.target = _ at passive
    rw [owner,old,passive]
    exact base.2.2.2.1
  obtain ⟨fwd,rev⟩ := barred_with_other h.book h.notice a.history.second a.knownThrough
    (parties_barred _ _ mismatch) ids
  have f := fwd.trans run
  have b := rev.trans run
  refine ⟨⟨d,x,first,r⟩,(Family.witness_iff ..).mpr ⟨⟨eq,date,firstRun,rest.1.2.2.2.1,?_⟩,?_⟩⟩
  · intro ns mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact f
    · obtain rfl : ns = notices .reverse a.history := by simpa using tail
      exact b
  · intro v _
    cases v with
    | transfer => exact transfer
    | defence => exact ((Composition.witness_iff ..).mp rest).1
    | first => exact SetoffPostingConsistency.posting_witness _ firstRun
    | forward => exact SetoffPostingConsistency.posting_witness _ f
    | reverse => exact SetoffPostingConsistency.posting_witness _ b

/-- Все пять проекций однозначно задают результат дела, в том числе
функцию, отвечающую на любое возражение нового должника. -/
theorem unique_outcome (a : Assessment (History P I) Unit) (valid : domain a) :
    ∃ o, Composition.Witness (model P I) a o ∧
      ∀ q, Composition.Witness (model P I) a q → q = o := by
  obtain ⟨o,wo⟩ := jointly_realizable a valid
  refine ⟨o,wo,?_⟩
  intro q wq
  obtain ⟨co,partsO⟩ := (Family.witness_iff ..).mp wo
  obtain ⟨cq,partsQ⟩ := (Family.witness_iff ..).mp wq
  have decision := cq.1.trans co.1.symm
  have defenceO := (partsO .defence trivial).1
  have defenceQ := (partsQ .defence trivial).1
  have defence : q.defence = o.defence :=
    Prod.ext (defenceQ.1.trans defenceO.1.symm) (defenceQ.2.trans defenceO.2.symm)
  have first := Except.ok.inj (cq.2.2.1.symm.trans co.2.2.1)
  have batch := Except.ok.inj ((cq.2.2.2.2 _ (.head _)).symm.trans (co.2.2.2.2 _ (.head _)))
  cases q
  cases o
  simp_all

end Obligations.Audit.AssumedSetoffFamily
