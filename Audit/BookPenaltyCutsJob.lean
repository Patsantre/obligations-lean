import Audit.BookPenaltyCutsEpisode
namespace Obligations.Audit.BookPenaltyCuts
open Penalty BookForfeit
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K]

variable (c : Case K) (key : K) (i : Incident K P)

def criteria (g : Grounds) :=
  (∀ b : Bool, (ordinary g).review (if b then .contract else .statute) =
    if eligible g b then .mayReduce else .noGround) ∧
  ((ordinary g).review .increasedStatute = .classifyIncrease ↔ eligible g false ≠ eligible g true)

local notation "O" => c.selected.origin
local notation "H" => c.hearing

def consistent := chosen c key ∧ criteria c.hearing.grounds ∧
  ∃ m award, exercise c key i m ∧ explains O H award

def test := sourceOK c key && history c i && valid O H && decide (bottom O H ≤ top O H)

theorem exactTest (id : i.debtId = key) (basis : i.basis = .contract) :
    test c key i = true ↔ consistent c key i := by
  simp only [test,Bool.and_eq_true,sourceExact,historyExact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨sel,⟨m,h⟩⟩,v⟩,le⟩
    exact ⟨sel,⟨primary_review _,disputed _⟩,m,bottom O H,⟨h,assessed c key i id basis sel m h⟩,
      (explainsExact ..).mpr ⟨v,Nat.le_refl _,le⟩⟩
  rintro ⟨sel,_,m,k,h,e⟩
  obtain ⟨v,a,b⟩ := (explainsExact ..).mp e
  exact ⟨⟨⟨sel,m,h.1⟩,v⟩,Nat.le_trans a b⟩

theorem awardAt (ok : consistent c key i) (k : Nat) :
    (∃ m, exercise c key i m ∧ explains O H k) ↔ bottom O H ≤ k ∧ k ≤ top O H := by
  obtain ⟨_,_,m,n,h,e⟩ := ok
  exact ⟨fun ⟨_,_,a⟩ => ((explainsExact ..).mp a).2,
    fun a => ⟨m,h,(explainsExact ..).mpr ⟨((explainsExact ..).mp e).1,a⟩⟩⟩

theorem forecast (ok : consistent c key i) (paid out : Nat) :
    (∃ m k, exercise c key i m ∧ explains O H k ∧
      max k c.hearing.loss - paid = out) ↔
    max (bottom O H) c.hearing.loss - paid ≤ out ∧ out ≤ max (top O H) c.hearing.loss - paid := by
  constructor
  · rintro ⟨m,k,h,e,rfl⟩
    have := (awardAt c key i ok k).mp ⟨m,h,e⟩
    omega
  intro a
  obtain ⟨_,_,m,n,h,e⟩ := ok
  obtain ⟨v,l,u⟩ := (explainsExact ..).mp e
  refine ⟨m,max (bottom O H) (min (top O H) (out+paid)),h,
    (explainsExact ..).mpr ⟨v,?_,?_⟩,?_⟩ <;> omega

end Obligations.Audit.BookPenaltyCuts
