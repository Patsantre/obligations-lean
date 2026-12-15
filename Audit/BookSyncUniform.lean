import Audit.BookSyncLegal
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

open IndependentGuarantee.BeneficiaryLiability (Shares)

theorem uniform {D A V : Type} (stamp : I → D) (obs : I → Option V) (project : A → V)
    (allowed : D → A → Prop) (consistent : ∀ i j, stamp i = stamp j → sameWhenKnown (obs i) (obs j))
    (available : ∀ i, ∃ x, allowed (stamp i) x ∧ ∀ v, obs i = some v → project x = v) :
    ∃ f : I → A, (∀ i, allowed (stamp i) (f i) ∧ ∀ v, obs i = some v → project (f i) = v) ∧
      ∀ i j, stamp i = stamp j → f i = f j := by
  let ok (k : D) (x : A) := allowed k x ∧ ∀ j, stamp j = k → ∀ v, obs j = some v → project x = v
  have found (i : I) : ∃ x, ok (stamp i) x := by
    by_cases hit : ∃ j v, stamp j = stamp i ∧ obs j = some v
    · obtain ⟨j,v,e,h⟩ := hit
      obtain ⟨x,p,q⟩ := available j
      exact ⟨x,e ▸ p,fun l a w b => (q v h).trans (consistent j l (e.trans a.symm) v w h b)⟩
    obtain ⟨x,p,_⟩ := available i
    exact ⟨x,p,fun j e v h => (hit ⟨j,v,e,h⟩).elim⟩
  refine ⟨fun i => (found i).choose,fun i => ⟨(found i).choose_spec.1,
    (found i).choose_spec.2 i rfl⟩,?_⟩
  intro i j e
  have same : ok (stamp i) = ok (stamp j) := congrArg ok e
  exact choose_eq same (found i) (found j)
where
  choose_eq {p q : A → Prop} (e : p = q) (l : ∃ x, p x) (r : ∃ x, q x) :
      l.choose = r.choose := by subst q; rfl

def resolved (rows : I → Row) (c : I → Option Nat) (b : I → Shares) :=
  (∀ i, PenaltyConsistency.court.possible (hearingOf (rows i)) (c i) ∧
    GuaranteeLossConsistency.model.possible (lossOf (rows i)) (b i) ∧
    (∀ v, (rows i).award = some v → c i = v) ∧
    (∀ v, (rows i).amount = some v → ((b i).bank : Int) = v)) ∧
  (∀ i j, (rows i).hearing = (rows j).hearing → c i = c j) ∧
  (∀ i j, (rows i).loss = (rows j).loss → b i = b j)

theorem complete_rows (rows : I → Row) (k : Desk.Register) (reg : exactRegister rows k)
    (good : ∀ i, legal (rows i)) : ∃ c b, resolved rows c b := by
  have pairs (i j) := Desk.together (records reg i) (records reg j)
  obtain ⟨c,law,cs⟩ := uniform (fun i => (rows i).hearing) (fun i => (rows i).award) id
    (fun x => PenaltyConsistency.court.possible ⟨x.history,x.cut,x.known,x.reading⟩)
    (fun i j => (pairs i j).1) (fun i => (good i).1)
  obtain ⟨b,loss,bs⟩ := uniform (fun i => (rows i).loss) (fun i => (rows i).amount)
    (fun s : Shares => (s.bank : Int))
    (fun x => GuaranteeLossConsistency.model.possible ⟨x.history,x.cut,x.known,x.reading⟩)
    (fun i j => (pairs i j).2) (fun i => (good i).2)
  exact ⟨c,b,fun i => ⟨(law i).1,(loss i).1,(law i).2,(loss i).2⟩,cs,bs⟩

end Obligations.Audit.BookSync
