import Audit.BookWorkRecovery
import Audit.AccordDischargeConsistency
import Audit.ForgivenessConsentConsistency
import Audit.NovationConsentConsistency
import Audit.BookProfile

namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open AccordDischargeConsistency (Stage Reading)
variable {P : Type} [DecidableEq P]

structure Account (P : Type) where
  key : Target String P
  first : Nat
  due : Nat
  rest : Nat
  positive : 0 < rest
  smaller : rest < due

variable (a : Account P)
def t (d : Nat) : Moment := ⟨a.first+d,0⟩
def yes := Evidence.decided true (t a 0)
def base : Book String P :=
  let k := a.key
  let r := Damages.Ref.mk k.contract k.duty "остаток" k.debtor k.creditor (t a 1)
  {duties := [⟨{schedule := ⟨r,t a 0,a.due,[⟨t a 1,a.due⟩],[],t a 6⟩},true⟩]}

def alternative (old : String) := if old = "вещь" then "другая вещь" else "вещь"
theorem different (old : String) : old ≠ alternative old := by
  unfold alternative
  split <;> simp_all <;> decide

def reading (profile : BookReadings.Profile) : Reading :=
  if profile.deferred then .deferred else .sarbash

def terms (r : Reading) (part : Bool) : Accord.Agreement String P :=
  {id := "отступное",debt := a.key,substitute := alternative a.key.duty,different := different _,
   signed := match r with | .sarbash => t a 4 | .deferred => t a 2
   period := .agreed (t a 4),debtorAssented := yes a,creditorAssented := yes a,
   lawful := yes a,consistentWithNature := yes a,
   coverage := if part then .named [⟨a.key,.part ⟨a.rest,a.due⟩,none⟩] else .wholeFamily}

def transfer : Accord.Transfer String P :=
  {fromParty := a.key.debtor,toParty := a.key.creditor,item := alternative a.key.duty,
   offered := t a 4,tendered := .decided true (t a 4),conforms := .decided true (t a 4),
   received := some (t a 4,.decided true (t a 4))}

def atStage : Stage → Moment | .beforeReceipt => t a 3 | .receipt => t a 4

def observe (r : Reading) (part : Bool) (s : Stage) := do
  let deal := terms a r part
  let cut := atStage a s
  let b ← deal.bookAt (base a) (some (transfer a)) cut (t a 6)
  let amount ← b.remaining a.key cut (t a 6)
  let position ← deal.original (base a) (some (transfer a)) a.key cut (t a 6)
  return (amount,position)

/-- Сопоставляются только три уровня контрольного примера. -/
def units (n : Nat) := if n = 3 then a.due else if n = 1 then a.rest else 0
def liftPosition (p : Accord.OriginalPosition) : Nat × Accord.OriginalPosition :=
  (units a p.remaining,⟨units a p.remaining,
    ⟨units a p.demandablePastDue.certain,units a p.demandablePastDue.possible⟩⟩)

def template (r : Reading) (part : Bool) : Assessment Bool Reading :=
  ⟨part,⟨4,0⟩,⟨6,0⟩,r⟩

def after (part : Bool) := if part then a.rest else 0

def check (r : Reading) (part : Bool) :=
  let n := after a part
  let free := match r with | .sarbash => a.due | .deferred => n
  observe a r part .beforeReceipt = .ok (a.due,⟨a.due,⟨free,free⟩⟩) ∧
  observe a r part .receipt = .ok (n,⟨n,⟨n,n⟩⟩)

def accordLaw (r : Reading) (part : Bool) (balance : Nat) :=
  (∃ o, Witness AccordDischargeConsistency.model (template r part) o ∧
    ∀ s, observe a r part s = .ok (liftPosition a (o s))) ∧
  (observe a r part .receipt).map Prod.fst = .ok balance ∧ balance < a.due

theorem accord_exact (r : Reading) (part : Bool) (balance : Nat) :
    accordLaw a r part balance ↔ check a r part ∧ balance = after a part := by
  constructor
  · rintro ⟨⟨o,w,matchAll⟩,paid,_⟩
    have before := matchAll .beforeReceipt
    have final := matchAll .receipt
    rw [w.1] at before final
    rw [final] at paid
    have same := (Except.ok.inj paid).symm
    cases r <;> cases part <;> exact ⟨⟨before,final⟩,same⟩
  · rintro ⟨⟨before,final⟩,rfl⟩
    obtain ⟨o,w⟩ := AccordDischargeConsistency.accord_realizable (template r part) ⟨rfl,rfl⟩
    refine ⟨⟨o,w,?_⟩,?_,?_⟩
    · intro s
      rw [w.1]
      cases r <;> cases part <;> cases s <;> first | exact before | exact final
    · rw [final]; rfl
    · cases part
      · exact Nat.lt_trans a.positive a.smaller
      · exact a.smaller

end Obligations.Audit.BookExit
