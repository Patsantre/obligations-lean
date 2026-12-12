import Audit.NovationCollections
import Audit.DesignatedTransferParagraphs

namespace Obligations.Audit.CollectionTransfers
open Consistency MultipleSureties Surety

/-- На срезе имеется только основной долг. Каждый платёж назначен на одну
конкретную обязанность. Внешняя комиссия не уменьшает сумму поступления. -/
structure History (I P : Type) where
  caseFile : NovationCollections.History I P
  fee : Nat → Bool → Nat
  other : Nat → Bool → Nat

structure Outcome (I P : Type) where
  caseResult : NovationCollections.Outcome I P
  entries : Nat → Bool → DesignatedTransferParagraphs.Outcome

variable {I P : Type} [DecidableEq I] [DecidableEq P]

def initial (a : Assessment (History I P) Priority) : Assessment (NovationCollections.History I P) Priority :=
  ⟨a.history.caseFile,a.cut,a.knownThrough,a.reading⟩

def domain (a : Assessment (History I P) Priority) := NovationCollections.domain (initial a)

def cash (r : Row I) (debtor : Bool) :=
  if debtor then r.payment.debtor else r.payment.cash

def opening (r : Row I) (debtor : Bool) :=
  if debtor then r.opening else r.question.afterDebtor

def applied (r : Row I) (debtor : Bool) :=
  if debtor then r.fromDebtor else r.credit

def transfer (h : History I P) (n : Nat) (debtor : Bool) : DesignatedTransferParagraphs.History :=
  let row := (NovationCollections.rows h.caseFile).get? n
  {debt := ⟨0,0,(row.map (fun r => opening r debtor)).getD 0,0⟩,
   transfer := ⟨(row.map (fun r => cash r debtor)).getD 0,h.fee n debtor⟩,
   order := PaymentComponents.statutory,received := h.caseFile.file.ledger.asOf,
   otherDebt := h.other n debtor}

def localCase (a : Assessment (History I P) Priority) (n : Nat) (d : Bool) :
    Assessment DesignatedTransferParagraphs.History Unit :=
  ⟨transfer a.history n d,a.cut,a.knownThrough,()⟩

def active (h : History I P) (n : Nat) (d : Bool) :=
  ∃ r, (NovationCollections.rows h.caseFile).get? n = some r ∧ 0 < cash r d

def link (h : History I P) (r : Row I) (n : Nat) (d : Bool)
    (e : DesignatedTransferParagraphs.Outcome) :=
  e.shares.first = applied r d ∧ e.shares.second = 0 ∧
  e.accounts (.debt .first) + applied r d = opening r d ∧
  e.accounts (.debt .second) = h.other n d ∧
  e.accounts .unapplied + applied r d = cash r d ∧
  e.transfer.debit = cash r d + h.fee n d ∧ e.transfer.fee = h.fee n d

def possible (a : Assessment (History I P) Priority) (o : Outcome I P) :=
  NovationCollections.possible (initial a) o.caseResult ∧
  ∀ n d, active a.history n d →
    DesignatedTransferParagraphs.agrees (localCase a n d) (o.entries n d) ∧
    ∀ r, o.caseResult.rows.get? n = some r → link a.history r n d (o.entries n d)

inductive View (I P : Type) where
  | prior (v : NovationCollections.View I P)
  | transfer (n : Nat) (debtor : Bool) (topic : DesignatedTransferParagraphs.Topic)

def paragraph : View I P → Paragraphs.Paragraph
  | .prior v => NovationCollections.paragraph v
  | .transfer _ _ t => DesignatedTransferParagraphs.paragraph t

def parts (I P : Type) [DecidableEq I] [DecidableEq P] :
    View I P → Family.Part (History I P) Priority (Outcome I P)
  | .prior v =>
    let part := NovationCollections.parts I P v
    {Family.part part.localModel ⟨fun h => part.inputs.facts h.caseFile,part.inputs.reading⟩
      (fun o => part.outcome o.caseResult) with applies := fun a => part.applies (initial a)}
  | .transfer n d t =>
    let part := DesignatedTransferParagraphs.part t
    {Family.part part.localModel ⟨fun h => part.inputs.facts (transfer h n d),fun _ => part.inputs.reading ()⟩
      (fun o => part.outcome (o.entries n d)) with applies := fun a => active a.history n d}

def applications (I P : Type) [DecidableEq I] [DecidableEq P] :
    ParagraphSources.Applications (View I P) (History I P) Priority (Outcome I P) :=
  ⟨paragraph,parts I P,by
    intro v
    cases v with
    | prior v => exact (NovationCollections.applications I P).registered v
    | transfer _ _ t => exact DesignatedTransferParagraphs.registered t⟩

def model (I P : Type) [DecidableEq I] [DecidableEq P] := Family.model (parts I P) domain possible

theorem credit_exact (b : Nat) (room : I → Nat) (ps : List (Payment I)) (r : Row I)
    (mem : r ∈ journal b room ps) (d : Bool) : applied r d = min (cash r d) (opening r d) := by
  induction ps generalizing b room with
  | nil => cases mem
  | cons p ps ih =>
    rw [journal] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · cases d
      · rfl
      · exact Nat.min_comm _ _
    · exact ih _ _ rest

theorem local_valid (a : Assessment (History I P) Priority) (valid : domain a) (n : Nat) (d : Bool) :
    DesignatedTransferParagraphs.valid (localCase a n d) := by
  have date : a.cut = a.knownThrough := valid.1.1
  have stamp : a.history.caseFile.file.ledger.asOf = a.knownThrough :=
    Setoff.evaluate_dated _ _ _ _ valid.1.2.2.2.2.1
  change a.knownThrough.before a.cut = false ∧ a.cut.before a.history.caseFile.file.ledger.asOf = false
  simp [stamp,date,Moment.before]

private theorem linked (h : History I P) (n : Nat) (d : Bool) (r : Row I)
    (hit : (NovationCollections.rows h.caseFile).get? n = some r) :
    link h r n d (DesignatedTransferParagraphs.statement (transfer h n d)) := by
  obtain ⟨len,eq⟩ := List.get?_eq_some.mp hit
  have mem : r ∈ NovationCollections.rows h.caseFile := eq ▸ List.get_mem _ _ len
  have c := credit_exact _ _ _ _ mem d
  simp [link,transfer,hit,DesignatedTransferParagraphs.statement,PaymentComponents.Debt.total,
        PerformanceCosts.Transfer.debited,c]
  omega

theorem joint : JointlyRealizable (model I P) := by
  intro a valid
  obtain ⟨o,w⟩ := NovationCollections.joint (initial a) valid
  have exactRows := NovationCollections.exact_rows (initial a) valid o w
  have each (n d) := (Family.witness_iff ..).mp
    ((DesignatedTransferParagraphs.outcome_exact _ (local_valid a valid n d) _).mpr rfl)
  let entries := fun n d => DesignatedTransferParagraphs.statement (transfer a.history n d)
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  refine ⟨⟨o,entries⟩,(Family.witness_iff ..).mpr ⟨⟨ok,?_⟩,?_⟩⟩
  · intro n d _
    refine ⟨(each n d).1,?_⟩
    intro r hit
    change o.rows.get? n = some r at hit
    rw [exactRows] at hit
    exact linked _ _ _ _ hit
  · intro v h
    cases v with
    | prior v => exact all v h
    | transfer n d t => exact (each n d).2 t (by cases t <;> trivial)

theorem registry_joint : JointlyRealizable
    (Family.model (applications I P).atParagraph domain possible) :=
  ((applications I P).joint_iff domain possible).mpr joint

theorem prior (a : Assessment (History I P) Priority) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) :
    Composition.Witness (NovationCollections.model I P) (initial a) o.caseResult := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  exact (Family.witness_iff ..).mpr ⟨ok.1,fun v => all (.prior v)⟩

theorem exact_entry (a : Assessment (History I P) Priority) (valid : domain a) (o : Outcome I P)
    (w : Composition.Witness (model I P) a o) (n d) (h : active a.history n d) :
    o.entries n d = DesignatedTransferParagraphs.statement (transfer a.history n d) := by
  obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
  apply (DesignatedTransferParagraphs.outcome_exact _ (local_valid a valid n d) _).mp
  exact (Family.witness_iff ..).mpr ⟨(ok.2 n d h).1,fun t _ => all (.transfer n d t) h⟩

end Obligations.Audit.CollectionTransfers
