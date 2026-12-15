import Audit.BookFillPluralRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookCoDebtors BookLodging PluralObligation
variable {P : Type} [DecidableEq P] {price : BookDeposit.Ledger P}
variable (w : GroupFile price) (t : BookReadings.Terms) (r : Profile)
local notation "XG" => w.group
local notation "O" => BookDeposit.totals price
local notation "J" => groupBlock w
local notation "I" => groupSource w
variable (y : (groupBlock w).values)

def memberClaim (i : Fin w.n) : PersonalDefenceConsistency.Claim P Nat :=
  ⟨price.seller,w.group.parties.member i,.perform (BookCoDebtors.remaining w.group)⟩

theorem personal_joint (h : Block.solved t r J I y) (i : Fin w.n) :
    (y .joint).passes i (BookCoDebtors.remaining w.group) ↔
      ¬ w.group.defence ∧ y .personal (memberClaim w i) := by
  have check := (h .personal).1 (memberClaim w i)
  have matchClaim : y .personal (memberClaim w i) ↔ (w.group.facts i).PassesTwoChecks := by
    rw [← member_record w i]
    exact check.trans (and_iff_right ⟨rfl,rfl,rfl⟩)
  have solid := (h .joint).1.2.2 i (BookCoDebtors.remaining w.group)
  rw [solid,matchClaim,(group_read w t r y h).1]
  exact and_iff_right w.pool.unpaid |>.trans (and_iff_right (Nat.le_refl _))

def sharedBalance :=
  (y .competing).route = .competing ∧ (y .competing).balance = .error .competingDemands ∧
  (y .joint).balance = (y .deposit).credited ∧
  (y .deposit).credited + BookCoDebtors.credited w.group = (O).due ∧
  sumMembers w.n (y .shares) + BookCoDebtors.credited (sharesOnly w) = (O).due ∧
  (y .recourse).externalBalance = 0 ∧ (y .recourse).payer = price.buyer ∧
  (∀ i, (y .recourse).internalBalance i =
    some (if i = w.group.buyer then 0 else w.group.shares.amount i)) ∧
  sumMembers w.n (fun i => ((y .recourse).internalBalance i).getD 0) +
    w.group.shares.amount w.group.buyer = (O).due ∧
  ∀ i, (y .joint).passes i (BookCoDebtors.remaining w.group) ↔
    ¬ w.group.defence ∧ y .personal (memberClaim w i)

theorem shared_balance (h : Block.solved t r J I y) : sharedBalance w y := by
  obtain ⟨balance,shares,route,blocked,credited⟩ := group_read w t r y h
  obtain ⟨zero,payer,_,each,total⟩ := (h .recourse).1
  refine ⟨route,blocked,balance.trans credited.symm,?_,?_,zero,?_,?_,?_,personal_joint w t r y h⟩
  · rw [credited]
    exact ((BookCoDebtors.exact_result _ _).mp (realize w.group)).2
  · rw [shares]
    exact ((BookCoDebtors.exact_result _ _).mp (realize (sharesOnly w))).2
  · exact payer.trans ((congrArg w.group.parties.member w.samePayer).trans w.group.same)
  · intro i
    rw [each,RecourseConsistency.scheduled_eq]
    change ((recovery w).recovery.gross i).map (fun n => n - 0) = _
    by_cases same : i = w.group.buyer <;> simp [recovery,internal,Recourse.Recovery.gross,w.samePayer,same]
  have sum := total rfl
  simp only [show (y .recourse).internalBalance = _ from funext each]
  rw [← w.samePayer]
  simpa [groupSource,recovery,internal,Block.request] using sum

end Obligations.Audit.BookFill
