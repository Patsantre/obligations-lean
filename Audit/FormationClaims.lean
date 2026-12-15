import Audit.FormationHistory

namespace Obligations.Audit.FormationClaims
open Formation FormationCheck CreditMoneyCatalog CreditMoneyLife
open Consistency Composition SeveralDebtors
open Surety
variable {P : Type} [DecidableEq P]

structure Defence where
  facts : ClaimFacts
  event : Option PersonalEvent

def Defence.current (d : Defence) := d.event.elim d.facts (fun e => e.apply d.facts)

abbrev Question (P : Type) := PersonalDefenceConsistency.Claim P Nat

def accepts (k : Key P) (n : Nat) (d : Defence) (q : Question P) :=
  n ≠ 0 ∧ q.claimant = k.creditor ∧ q.respondent = k.debtor ∧
    q.requested = .perform n ∧ d.current.PassesTwoChecks

def history (k : Key P) (n : Nat) (c : ClaimFacts) (ev : PersonalEvent) :
    PersonalDefenceConsistency.History P Nat :=
  ⟨k.creditor,fun _ => .perform n,
    fun p => if p = k.debtor then c else ⟨False,False,False⟩,k.debtor,ev⟩

def apps (P : Type) [DecidableEq P] :
    ParagraphSources.Applications Bool (PersonalDefenceConsistency.History P Nat) Unit
      (Question P → Prop) where
  number i := if i then ⟨.notion,0⟩ else ⟨.notion,2⟩
  part _ := Family.part (PersonalDefenceConsistency.model P Nat) Projection.identity id
  registered := by
    intro i
    cases i <;> exact .typeArg P (.typeArg Nat (.arg inferInstance .direct))

def model (P : Type) [DecidableEq P] :=
  Family.model (apps P).atParagraph (PersonalDefenceConsistency.model P Nat).admissible
    (fun _ _ => True)

theorem identity (k : Key P) (n : Nat) (c : ClaimFacts) (ev : PersonalEvent)
    (t : Moment) (x : Question P → Prop) (w : Witness (PersonalDefenceConsistency.model P Nat)
      ⟨history k n c ev,t,t,()⟩ x) (q : Question P) :
    x q ↔ q.claimant = k.creditor ∧ q.respondent = k.debtor ∧
      q.requested = .perform n ∧ (ev.apply c).PassesTwoChecks := by
  have h := w.1 q
  change x q ↔ (q.claimant = k.creditor ∧ q.respondent = q.respondent ∧
    q.requested = .perform n) ∧ (record (history k n c ev).facts k.debtor ev
      q.respondent).PassesTwoChecks at h
  by_cases e : q.respondent = k.debtor
  · simpa [record,history,e,and_assoc] using h
  simpa [record,history,e,ClaimFacts.PassesTwoChecks] using h

theorem registered (k : Key P) (n : Nat) (nz : n ≠ 0) (c : ClaimFacts)
    (ev : PersonalEvent) (t : Moment) : Witness (model P)
      ⟨history k n c ev,t,t,()⟩ (accepts k n ⟨c,some ev⟩) := by
  obtain ⟨x,w⟩ := PersonalDefenceConsistency.personalDefence_realizable P Nat
    ⟨history k n c ev,t,t,()⟩ (by simp [PersonalDefenceConsistency.model,Moment.before])
  have eq : x = accepts k n ⟨c,some ev⟩ := by
    funext q
    apply propext
    rw [identity k n c ev t x w q]
    simp [accepts,nz,Defence.current,Option.elim]
  rw [← eq,model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  exact ⟨trivial,fun _ _ => w⟩

theorem principal (k : Key P) (n : Nat) (d : Defence) (q : Question P) :
    accepts k n d q ↔ n ≠ 0 ∧
      (Obligation.mk k.debtor k.creditor (.perform n)).MatchesClaim
        q.claimant q.respondent q.requested ∧ d.current.PassesTwoChecks := by
  simp [accepts,Obligation.MatchesClaim,and_assoc]

end Obligations.Audit.FormationClaims
