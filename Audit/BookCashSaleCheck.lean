import Audit.BookCashSaleJoint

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

def applicableEntry (e : RegistryEntry K P) :=
  e.ref.covers c.facts.source (resale g p a r c).proposal && e.registry == c.registry &&
    e.kind == .registered && !c.reliance.acquired.before e.time

def chronology :=
  c.facts.entries.all fun e =>
    decide (applicableEntry g p a r c e = true → e.time.before c.facts.agreed = false)

def passing :=
  match document g p a r c with
  | .error _ => false
  | .ok doc => doc.onTransfer.toOption.any fun (b : Account K P doc.claim.quantity) => b.finding.passes

theorem passing_iff : passing g p a r c = true ↔
    ∃ doc b, document g p a r c = .ok doc ∧ doc.onTransfer = .ok b ∧ b.finding.passes = true := by
  unfold passing
  cases document g p a r c with
  | error => simp
  | ok doc =>
    simp only [Except.ok.injEq]
    constructor
    · cases e : doc.onTransfer with
      | error => intro h; contradiction
      | ok b => exact fun h => ⟨doc,b,rfl,e,h⟩
    · rintro ⟨_,b,rfl,e,ok⟩
      rw [e]
      exact ok

def supportedSale :=
  c.buyer ≠ p.payer ∧ c.buyer ≠ s.buyer ∧ c.facts.source = (s.contract p.tender.contract).id ∧
  r.later = [resale g p a r c] ∧ (available g p a r).before c.arose = false ∧
  r.through.before (saleTime g p a r c) = false ∧ c.facts.publicity = .ordinary ∧
  c.facts.originalRegistry = some c.registry ∧ c.reliance.right = (soldClaim g p a r).id ∧
  c.reliance.purchaser ≠ p.payer ∧ c.reliance.purchaser ≠ c.buyer ∧
  c.reliance.purchaser ≠ s.buyer ∧ c.reliance.acquired.before (saleTime g p a r c) = false ∧
  chronology g p a r c = true ∧ passing g p a r c = true

instance saleDecidable : Decidable (supportedSale g p a r c) := by
  unfold supportedSale
  infer_instance

theorem supported_iff : supportedSale g p a r c ↔ scope g p a r c := by
  simp only [supportedSale,chronology,List.all_eq_true,decide_eq_true_eq,passing_iff]
  rfl

def lettersKnown := (NoticeCopies.letters r.copies).all (fun n => decide (n.delivery ≠ .unproved))

theorem known_iff : lettersKnown r = true ↔ fixed r := by
  simp [lettersKnown,fixed,List.all_eq_true]

def verifySale (choice : Option Nat) (breach : Bool) (effect : Effect) : Option Bool := do
  if supportedSale g p a r c ∧ lettersKnown r = true then
    let pass ← check g p a z days r ev qs ds choice
    let actual ← (result g p a r c).toOption
    return pass && (broken g p a r c == breach) && reviewForm g p a r c &&
      (actual == effect) && recordedSale g p a r c && ds.any (fun d => d.cut == saleTime g p a r c)
  else none

theorem verify_exact (ok : inputs g p a z days)
    (choice : Option Nat) (breach : Bool) (effect : Effect) :
    verifySale g p a z days r ev qs ds c choice breach effect = some true ↔
    scope g p a r c ∧ fixed r ∧ transfer g p a z days r ev qs ds c choice breach effect := by
  unfold verifySale
  split
  · rename_i h
    have sc := (supported_iff ..).mp h.1
    have known := (known_iff ..).mp h.2
    rw [transfer_exact g p a z days r ev qs ds c ok known sc]
    cases check g p a z days r ev qs ds choice <;> cases result g p a r c <;>
      simp [sc,known,Except.toOption,bind,Option.bind,pure,and_assoc]
  · rename_i h
    rw [supported_iff,known_iff] at h
    exact ⟨fun no => by contradiction,fun ⟨sc,k,_⟩ => False.elim (h ⟨sc,k⟩)⟩

theorem with_early_exact (ok : inputs g p a z days)
    (u : Refusal) (early : isolated g p days u)
    (choice : Option Nat) (breach : Bool) (effect : Effect) :
    verifySale g p a z days r ev qs ds c choice breach effect = some true ↔
      scope g p a r c ∧ fixed r ∧ ∃ o, refusalLaw g days u o ∧
        transfer g p a z days r ev qs ds c choice breach effect := by
  rw [verify_exact g p a z days r ev qs ds c ok]
  obtain ⟨o,w⟩ := refusal g p a z days u ok early
  exact ⟨fun ⟨sc,k,v⟩ => ⟨sc,k,o,w,v⟩,fun ⟨sc,k,_,_,v⟩ => ⟨sc,k,v⟩⟩

theorem sale_paragraphs :
    Paragraphs.Specializes CessionAdmissionConsistency.model
      (Paragraphs.entry ⟨.succession,6⟩).statement ∧
    Paragraphs.Specializes (FutureAssignmentConsistency.model (K := K) (P := P) (I := Unit))
      (Paragraphs.entry ⟨.succession,7⟩).statement ∧
    Paragraphs.Specializes (CessionRegistrationConsistency.model (K := K) (P := P) (I := Unit))
      (Paragraphs.entry ⟨.succession,8⟩).statement := by
  refine ⟨.direct,?_,?_⟩
  all_goals repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

end Obligations.Audit.BookCash
