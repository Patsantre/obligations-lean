import Audit.BookDiagnosisTransfer
import Audit.BookBatchRows
namespace Obligations.Audit.BookDiagnosis.Groups
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment BookFill BookClaimFrame
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X T : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party (bankFields Id Party V) missing)
variable (tag : Assessment (Lawsuits Id Party) Unit → Columns (BookBankGap.Field ⊕ X) → T)
variable (bank : BookBankGap.Case) (delta : Int)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day 0 D
local notation "P" => BookColumns.plan R W
local notation "Scope" => BookChronology.histories (Id := Id) (Party := Party) cut day
set_option quotPrecheck false
local notation "Hit" => ∀ i hm, s (bankRoot i) hm = bankItem bank (some delta) V i
local notation "O" => Full (bankFields Id Party V)
local notation "Sol" => possible R P tag Scope r
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable (old : Supply Id Party (bankFields Id Party V) missing)
local notation "D0" => rest terms old
local notation "R0" => refsAt (location p cut day D0)
local notation "W0" => whole p out a b other cut day 0 D0
local notation "P0" => BookColumns.plan R0 W0

theorem retain (hit : Hit) (quiet : Documents.isolatedRows old) (fixed : outsideBank old s)
    (group : Group) (missingOne : ¬ Sub Bank.pair group)
    (ord : b ≤ a) (stat : staticRows old)
    (cert : BookGround.certified R0 P0 tag r Scope) :
    Sol group := by
  have works0 : works R0 P0 Scope r := ⟨cert.2.2.1,cert.2.2.2.1⟩
  obtain ⟨o,_,h⟩ := shared_sheet p out a b other cut day 0 terms r old ord stat works0
  apply Transfer.omit p out a b other cut day 0 terms r s tag bank delta old hit quiet fixed group
    missingOne (setSurviving o 0) (fun xs => works0.1 (stamp cut day xs) rfl)
  intro xs
  exact (BookColumns.joint ..).mp (h xs 0 ⟨Nat.min_le_left _ _,Nat.zero_le _⟩)

theorem subsetTrial (xs : Lawsuits Id Party) (group : Group) (inc : Sub Bank.pair group)
    (test : trial R P tag Scope (Inside.docket cut day xs) r group) :
    trial R P tag Scope (Inside.seed cut day xs) r Bank.pair := by
  obtain ⟨w,h⟩ := test
  refine ⟨w,?_⟩
  intro q m mem
  apply h _ _ (inc _ mem)
  rcases List.mem_cons.mp m with rfl|m
  · exact Inside.covers ..
  rcases List.mem_cons.mp m with rfl|m
  · exact Inside.covers ..
  · cases m

theorem criterion (hit : Hit) (quiet : Documents.isolatedRows old) (fixed : outsideBank old s)
    (ord : b ≤ a) (stat : staticRows old)
    (cert : BookGround.certified R0 P0 tag r Scope)
    (suff : BookBankGap.passes bank delta = true → BookGround.certified R P tag r Scope)
    (xs : Lawsuits Id Party) (group : Group) :
    (trial R P tag Scope (Inside.docket cut day xs) r group ↔ Sol group) ∧
    (Sol group ↔ (Sub Bank.pair group → BookBankGap.passes bank delta = true)) := by
  have need (test : trial R P tag Scope (Inside.docket cut day xs) r group)
      (inc : Sub Bank.pair group) : BookBankGap.passes bank delta = true :=
    Inside.needed p out a b other cut day 0 terms r s tag bank delta hit xs
      (subsetTrial p out a b other cut day terms r s tag xs group inc test)
  have yes (test : Sub Bank.pair group → BookBankGap.passes bank delta = true) : Sol group := by
    by_cases inc : Sub Bank.pair group
    · have h := suff (test inc)
      exact weaken R P tag Scope r (fun _ _ => ParagraphReview.covers _)
        ((BookDiagnosis.all105 R P tag Scope r h.1).mpr h)
    exact retain p out a b other cut day terms r s tag bank delta old hit quiet fixed group inc ord stat cert
  have restrictTest := fun h : Sol group => (compact ..).mp h (Inside.docket cut day xs)
  exact ⟨⟨fun h => yes (need h),restrictTest⟩,fun h => need (restrictTest h),yes⟩
end Obligations.Audit.BookDiagnosis.Groups
