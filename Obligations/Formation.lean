import Obligations.ForgivenessTerms
import Obligations.Sale

/-! С. В. Сарбаш, гл. 1, § 1, п. 2, с. 12–15.
Проверяется одно заявленное основание возникновения денежной обязанности.
Отрицательный результат относится только к этой версии происхождения долга.
Квалификация факта и его доказанность поступают раздельно. -/
namespace Obligations.Formation
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Discharge (Target)
variable {P : Type}

inductive Effect where
  | create | modify | terminate
  deriving DecidableEq

inductive Ground where
  | agreement (effect : Effect)
  | otherTransaction (effect : Effect)
  | harm
  | enrichment
  | otherFact (provision : String)
  | lawAlone
  deriving DecidableEq

def Ground.creates : Ground → Bool
  | .agreement .create | .otherTransaction .create | .harm | .enrichment => true
  | .otherFact rule => rule != ""
  | _ => false

structure Origin (P : Type) where
  target : Target String P
  principal : Nat
  ground : Ground
  occurred : Moment
  arose : Moment
  happened : Evidence
  qualifies : Evidence
  deriving DecidableEq

def established (o : Origin P) (cut seen : Moment) : Prop :=
  o.ground.creates = true ∧ o.arose.before o.occurred = false ∧
  cut.before o.arose = false ∧ seen.before cut = false ∧
  o.happened.atTime seen = some true ∧ o.qualifies.atTime seen = some true

def assess (o : Origin P) (cut seen : Moment) : Option Bool :=
  if seen.before cut || o.arose.before o.occurred then none
  else if !o.ground.creates || cut.before o.arose then some false
  else Delay.together [o.happened.atTime seen,o.qualifies.atTime seen]

private theorem both (a b : Option Bool) :
    Delay.together [a,b] = some true ↔ a = some true ∧ b = some true := by
  cases a with
  | none => simp [Delay.together]
  | some a =>
    cases b with
    | none => cases a <;> simp [Delay.together]
    | some b => cases a <;> cases b <;> simp [Delay.together]

theorem exact (o : Origin P) (cut seen : Moment) :
    assess o cut seen = some true ↔ established o cut seen := by
  unfold assess established
  split
  · rename_i h
    simp only [Bool.or_eq_true] at h
    rcases h with h|h <;> simp [h]
  rename_i h
  simp at h
  split
  · rename_i g
    simp at g
    rcases g with g|g <;> simp [g]
  rename_i g
  simp at g
  simp [both,h.1,h.2,g.1,g.2]

theorem insufficient (o : Origin P) (cut seen : Moment)
    (h : o.ground = .lawAlone ∨ o.ground = .agreement .modify ∨ o.ground = .agreement .terminate) :
    assess o cut seen ≠ some true := by
  intro yes
  have creates := ((exact ..).mp yes).1
  rcases h with h|h|h <;> rw [h] at creates <;> contradiction

def price (s : Sale P String) (contract duty : String) (signed : Moment)
    (happened qualifies : Evidence) : Origin P :=
  ⟨⟨contract,duty,s.buyer,s.seller⟩,s.priceRubles,.agreement .create,signed,signed,happened,qualifies⟩

theorem reciprocal (s : Sale P String) (contract duty : String) (signed : Moment)
    (happened qualifies : Evidence) :
    let o := price s contract duty signed happened qualifies
    s.PrincipalClaim o.target.creditor o.target.debtor (.perform (.pay o.principal)) ∧
    s.PrincipalClaim o.target.debtor o.target.creditor (.perform (.transferOwnership s.item)) := by
  exact ⟨(s.priceClaim_iff ..).mpr ⟨rfl,rfl,rfl⟩,(s.deliveryClaim_iff ..).mpr ⟨rfl,rfl,rfl⟩⟩

end Obligations.Formation
