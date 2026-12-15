import Audit.BookSolidaryCutsLedger
namespace Obligations.Audit.BookSolidaryCuts
open PluralObligation BookDemand BookDefence Consistency Composition
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k : Nat}
namespace PC
open PluralConsistency
def now : Surety.Moment := ⟨0,0⟩
def log (es : List (ExternalEvent n)) := es.map fun e => (now,e)

variable (face : Nat) (law : Grounds) (b : Start n) (es : List (ExternalEvent n))
def snapshot : History n :=
  ⟨b.multiple,face,law,log es,fun i => (b.initial i).facts,b.blocked⟩

theorem seen : eventsAt (snapshot face law b es) now = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e :: eventsAt (snapshot face law b es) now = e :: es
    rw [ih]

theorem same : ledger (snapshot face law b es) now = replay (opening n face) es := by
  unfold ledger
  rw [seen]
  rfl

def assess : Assessment (History n) Unit :=
  ⟨snapshot face law b es,now,now,()⟩

def result : Outcome n :=
  ⟨face - BookDemand.cash es,fun i q => (replay (opening n face) es).passesClaimChecks
    (fun j => (b.initial j).facts) b.blocked i q⟩

theorem unique (h : law.regime = .solidary) (o : Outcome n) :
    Witness solidary (assess face law b es) o ↔ o = result face b es := by
  have ok : solidary.admissible (assess face law b es) :=
    ⟨rfl,(solidary_iff _).mp h⟩
  have eq (v : Outcome n) (w : Witness solidary (assess face law b es) v) : v = result face b es := by
    have a := w.1.2.1
    change v.balance = face - (eventsAt (snapshot face law b es) now).foldr
      (fun e s => PluralConsistency.cash e + s) 0 at a
    rw [seen] at a
    have total : es.foldr (fun e s => PluralConsistency.cash e + s) 0 = BookDemand.cash es := by
      clear a w ok
      induction es with
      | nil => rfl
      | cons e es ih => rw [List.foldr,ih];cases e <;> simp [BookDemand.cash,PluralConsistency.cash]
    rw [total] at a
    have g : v.passes = (result face b es).passes := by
      funext i q
      have e := w.1.2.2 i q
      change (v.passes i q ↔ 0 < q ∧ q ≤ v.balance ∧ ¬ b.blocked = true ∧
        (b.initial i).facts.PassesTwoChecks) at e
      rw [a] at e
      simp only [result,Account.passesClaimChecks,each_debtor]
      exact propext e
    cases v
    simp_all only [result,Outcome.mk.injEq,and_self]
  obtain ⟨v,w⟩ := solidary_realizable _ ok
  exact ⟨eq o,fun e => (e.trans (eq v w).symm).symm ▸ w⟩

theorem personal (law : Grounds) (i j : Fin n) (ne : j ≠ i) (e : SeveralDebtors.PersonalEvent) (q : Nat) :
    (result face (update b (.personal i e)) es).passes j q ↔ (result face b es).passes j q := by
  have g := personal_event_preserves_other (snapshot face law b es) now i j ne e q
  rw [same] at g
  have a : (fun k => ((update b (.personal i e)).initial k).facts) =
      SeveralDebtors.record (snapshot face law b es).facts i e := by
    funext k
    by_cases u : k = i
    · subst k
      simp only [update,SeveralDebtors.record,snapshot,if_true]
      cases e <;> simp [Flags.apply,Flags.facts,SeveralDebtors.PersonalEvent.apply]
    simp [update,SeveralDebtors.record,snapshot,u]
  simp only [result,a]
  exact g

end PC
end Obligations.Audit.BookSolidaryCuts
