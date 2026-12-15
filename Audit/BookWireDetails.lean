import Audit.BookWireJoint

namespace Obligations.Audit.BookWires
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open WireEpisode WireTransferParagraphs

def receiptRow (a z : Accounts s) (x : Entry K B L) (day : Nat) : Transfer :=
  ⟨⟨day,0⟩,(a.debt x.side).principal - (z.debt x.side).principal,.atPayment x.side⟩

def details (cut : Nat) : Accounts s → List (Entry K B L) → Accounts s → List Transfer → Prop
  | a,[],z,ts => z = a ∧ ts = []
  | a,x::xs,z,ts => ∃ mid day out rest,
      reports (payment w a x) day cut out ∧
      x.wire.accountsAsOf a (s.contract x.side).id x.amount cut = .ok mid ∧
      details cut mid xs z rest ∧
      ts = match day with
        | some n => if n ≤ cut then receiptRow a mid x n :: rest else rest
        | none => rest

theorem detailed (cut : Nat) (a : Accounts s) (xs : List (Entry K B L)) (z : Accounts s)
    (pri : ∀ i, (a.charges i).priority = (w.opening.charges i).priority)
    (tr : Trace w cut a xs z) :
    details w cut a xs z (project w a.debt (collect w cut xs)) := by
  induction xs generalizing a with
  | nil => exact ⟨tr,rfl⟩
  | cons x xs ih =>
    obtain ⟨mid,one,tail⟩ := tr
    have result := step_result w cut a x mid one
    obtain ⟨day,out,rep,post,p⟩ := one
    have eq : legalDay x.wire w.reading = some day :=
      (reports_exact (payment w a x) day cut).mp ⟨out,rep⟩
    have rest := ih mid (fun i => (p i).trans (pri i)) tail
    refine ⟨mid,day,out,_,rep,post,rest,?_⟩
    have no (invisible : ∀ d, day = some d → cut < d) : mid.debt = a.debt := by
      funext i
      rw [(result i).1]
      cases day with
      | none => simp [contribution,eq,zero]
      | some n => simp [contribution,eq,Nat.not_le_of_lt (invisible n rfl),zero]
    cases day with
    | none => simp [collect,eq,no (by simp)]
    | some n =>
      by_cases le : n ≤ cut
      · have step : mid.debt = update w a.debt ⟨n,x.side,x.amount⟩ := by
          funext i
          rw [(result i).1,pri]
          by_cases side : x.side = i <;> simp [contribution,eq,le,side,update,zero]
        simp only [collect,eq,le,if_true,project,transfer,paymentPart,receiptRow,step]
      · simp [collect,eq,le,no (by intro d e; cases e; omega)]

theorem ledger_details (h : Horizon) (book : Nat → Accounts s) (ok : WireBook.Ledger w book) :
    details w h.cut.day w.opening w.rows (book h.cut.day) (events w h) :=
  detailed w _ _ _ _ (fun _ => rfl) (ok h.cut.day)

theorem registered :
    Paragraphs.Specializes (bank (s := s) (B := B) (L := L))
      (Paragraphs.entry ⟨.performance,9⟩).statement ∧
    ∀ i, Paragraphs.Specializes (DesignatedTransferParagraphs.part i).localModel
      (Paragraphs.entry (DesignatedTransferParagraphs.paragraph i)).statement := by
  constructor
  · repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg
  · exact DesignatedTransferParagraphs.registered

end Obligations.Audit.BookWires
