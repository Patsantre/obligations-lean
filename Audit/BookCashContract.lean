import Audit.BookCashEstateJoint
import Audit.ContractTransferConsistency

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)
open ClaimTransfer.Priority
variable (x : Contest K P)
variable (e : Receipt K P)
open DebtAssumption
variable (out : Totals) (u : Shift K P)

/-- Отдельная попытка передать вторую договорную позицию на дату среза.
Указанные встречное право и обязанность исчерпывают её денежную опись. -/
structure Attempt (K P : Type) where
  id : K
  incoming : P
  credit : K
  quantity : Nat

variable (j : Attempt K P)

def proposed : Agreement K P :=
  ⟨⟨s.second.id,s.second.id,j.id,j.id,s.seller,s.buyer,j.incoming⟩,
    .debtors,⟨false,false,false⟩,.ordinary,none⟩

def dueTerms : ExerciseTerms :=
  {maturity := .fixed ⟨s.second.dueDay,s.second.dueDay,Nat.le_refl _⟩}

def duty : ContractTransfer.Duty K P Unit :=
  let n := ((days g.horizon.cut.day).debts .second).principal
  {source := {contract := s.second.id,claim := ⟨s.second.id,s.buyer,s.seller,(),n,true,.ordinary⟩, exercise := dueTerms (s := s),time := g.horizon.cut,through := g.horizon.cut}}

def credit : ContractTransfer.Credit K P Unit :=
  {origin := ⟨⟨j.credit,s.seller,s.buyer,(),j.quantity,true,.ordinary⟩,
    s.second.id,j.credit,g.horizon.cut,g.horizon.cut,dueTerms (s := s),none⟩}

def inventory : ContractTransfer.Case K P Unit :=
  let ag := proposed (s := s) j
  {source := ⟨s.second.id,s.buyer,s.seller,g.horizon.cut,[credit g j],[duty g days],[]⟩,
   agreement := ag,
   facts := {completeThrough := g.horizon.known,assents := ag.simultaneous g.horizon.cut},
   history := {register := {completeThrough := g.horizon.known}}}

def noVote : Decision := ⟨.noConsent,.originalOnly,some g.horizon.cut,none,false⟩

def attemptCase : Assessment (ContractTransferConsistency.History K P Unit) Unit :=
  ⟨⟨inventory g days j,noVote g,g.horizon.cut⟩,g.horizon.cut,g.horizon.known,()⟩

def attemptReady :=
  s.buyer ≠ s.seller ∧ s.buyer ≠ j.incoming ∧ s.seller ≠ j.incoming ∧
  0 < j.quantity ∧ g.horizon.known.before g.horizon.cut = false ∧
  (inventory g days j).check g.horizon.cut g.horizon.known = .ok ()

theorem valid_attempt (ok : attemptReady g days j) :
    (ContractTransferConsistency.model K P Unit).admissible (attemptCase g days j) := by
  obtain ⟨o,i,k,_,current,check⟩ := ok
  let f := inventory g days j
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  have result := f.agreement.ordinary_decision f.facts g.horizon.cut g.horizon.cut
    g.horizon.known none current (self _) o i k rfl rfl rfl rfl rfl (by intro t h; contradiction)
  have miss : ordinaryOutcome f.agreement.signers f.agreement.business g.horizon.cut
      g.horizon.cut none f.agreement.notBefore = noVote g := by
    change ordinaryOutcome .debtors _ _ _ none none = _
    simp [ordinaryOutcome,self,Id.run,noVote]
  refine ⟨check,rfl,result.trans (congrArg Except.ok miss),rfl,rfl,rfl,rfl,?_,self _⟩
  intro bad; cases bad

def refusalOfTransfer :=
  let f := inventory g days j
  ∃ d, Witness (ContractTransferConsistency.model K P Unit) (attemptCase g days j)
    (d,.originalOnly,false) ∧ f.assess g.horizon.cut g.horizon.known = .ok d ∧
    d.status = .invalid ∧ (∀ t, (f.debtAt d (duty g days) t).mode = .originalOnly) ∧
    ∀ doc, f.creditFile (credit g j) d.disposition g.horizon.cut g.horizon.known
      (d.voidFor j.credit) = .ok (some doc) →
      ∀ t finding, doc.proposal.atTime doc.claim doc.terms t = .ok finding → finding.passes = false

theorem failed_attempt (ok : attemptReady g days j) : refusalOfTransfer g days j := by
  obtain ⟨⟨d,pair⟩,w⟩ := ContractTransferConsistency.contract_realizable
    (attemptCase g days j) (valid_attempt g days j ok)
  have pairEq : pair = (.originalOnly,false) := w.1.2
  subst pair
  have read : (inventory g days j).assess g.horizon.cut g.horizon.known = .ok d :=
    w.2 g.horizon.cut () (.legal _) rfl
  have eq : d = _ := w.1.1
  refine ⟨d,w,read,?_,?_,?_⟩
  · rw [eq]; rfl
  · intro t
    exact w.2 t () (.debtor _) ⟨d,duty g days,read,.head _,rfl⟩
  · intro doc fileRead t finding report
    exact w.2 t () (.creditor finding) ⟨d,credit g j,doc,read,.head _,fileRead,report⟩

theorem contract_registered : Paragraphs.Specializes (ContractTransferConsistency.model K P Unit)
    (Paragraphs.entry ⟨.succession,15⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

end Obligations.Audit.BookCash
