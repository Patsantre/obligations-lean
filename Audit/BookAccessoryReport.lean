import Audit.BookAccessoryLimit
namespace Obligations.Audit.BookAccessory
open Security
variable {K P W : Type} [DecidableEq K] {n : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Plan where
  count : Nat
  sources : Fin count → Instrument String
  recovered : Fin count → Nat
  extra : Nat
  earlier : List Observation
  observed : Nat

def base : Position String String := ⟨"поставка","наследник","фонд",.contract,290,290,by decide⟩

def expand (p : Position String String) (s : Plan) :=
  fits p s.sources s.recovered ∧
  (∃ z, fits p s.sources (fun i => s.recovered i + z i) ∧ PluralObligation.sumMembers s.count z = s.extra) ∧
  ∃ cap, sameLimit s.earlier cap ∧
    s.observed = readAmount ((Instrument.mk p.id .surety true (some cap) false true).backing p)

def linked (s : Plan) :=
  (y .backing).1.backing () = .independentTerms ∧ expand (y .backing).1.principal s

def allowedPlan (s : Plan) :=
  fits base s.sources s.recovered ∧
  PluralObligation.sumMembers s.count s.recovered + s.extra ≤ ceiling base s.sources ∧
  let os := Observation.mk 290 s.observed :: s.earlier
  sameLimit os (lower os)

theorem plan_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Plan) : linked y s ↔ allowedPlan s := by
  obtain ⟨i,u,v,b,d,g,_⟩ := price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h
  have a : (y .backing).1.principal.basis = .contract := (h .backing).1.2.2.2.2.2.1.1
  have eq : (y .backing).1.principal = base := by
    generalize (y .backing).1.principal = p at i u v b d a ⊢
    cases p
    simp only [base,Position.mk.injEq]
    exact ⟨i,u,v,a,b,d⟩
  unfold linked allowedPlan expand
  rw [eq,and_iff_right g,← minimum_limit]
  apply and_congr_right
  intro valid
  rw [extend _ _ _ valid]
  apply and_congr_right
  intro _
  simp only [surety_limit base]
  simp [sameLimit,List.mem_cons,compatible,base,and_comm]

end Obligations.Audit.BookAccessory
