import Audit.BookRecourseCutsReserve
namespace Obligations.Audit.BookRecourseCuts
open PluralObligation Recourse BookSolidaryCuts BookDemand BookLossShare
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k face : Nat}
open BookMatrix (Vector)
variable (u : Case n face)

def fixed := accepts u && BookSharedMatrix.every n fun j =>
  !(allows u j 0 && allows u j 1)

theorem two (b : Vector n) (h : enough u b) (j : Fin n) : b j = 0 ∨ b j = 1 := by
  have e := h.1.1 j
  have le : spread u.failed 1 j ≤ 1 := by
    by_cases z : j = u.failed <;> simp [spread,BookMatrix.drop,z]
  have := Nat.le_trans e le
  omega

def cost (b : Vector n) := burden u.division u.failed u.loss b

theorem sameCost (b c : Vector n) (j : Fin n) :
    cost u b j = cost u c j ↔ b j = c j := by
  simp [cost,burden,extra]; omega

theorem variableAt (j : Fin n) :
    (allows u j 0 && allows u j 1) = true ↔
      ∃ b c, enough u b ∧ enough u c ∧ cost u b j ≠ cost u c j := by
  rw [Bool.and_eq_true,allowsExact,allowsExact]
  constructor
  · rintro ⟨⟨b,h,e⟩,c,k,t⟩
    exact ⟨b,c,h,k,fun eq => by have := (sameCost ..).mp eq; omega⟩
  rintro ⟨b,c,h,k,e⟩
  rw [Ne,sameCost] at e
  rcases two u b h j with a|a <;> rcases two u c k j with z|z
  · omega
  · exact ⟨⟨b,h,a⟩,c,k,z⟩
  · exact ⟨⟨c,k,z⟩,b,h,a⟩
  omega

theorem fixedExact :
    fixed u = true ↔ ∃ b, enough u b ∧ ∀ c, enough u c → cost u c = cost u b := by
  have neg (a : Bool) : (!a) = true ↔ ¬ a = true := by cases a <;> decide
  rw [fixed,Bool.and_eq_true,acceptsExact,BookSharedMatrix.everyExact]
  simp only [neg,variableAt]
  constructor
  · rintro ⟨⟨b,h⟩,f⟩
    refine ⟨b,h,?_⟩
    intro c k
    funext j
    exact Classical.byContradiction (fun e => f j ⟨c,b,k,h,e⟩)
  rintro ⟨b,h,eq⟩
  refine ⟨⟨b,h⟩,?_⟩
  rintro j ⟨v,w,k,t,e⟩
  exact e (congrFun ((eq v k).trans (eq w t).symm) j)

def recovery : Recovery u.division u.payer :=
  .loss u.failed u.other u.loss u.within

theorem balanceAt (b : Vector n) (h : enough u b) (v : Vector n) (m : v ∈ u.receipts) :
    sumMembers n (cost u b) = face ∧
    sumMembers n (net u.division u.failed u.loss v u.payer b) + sumMembers n v +
      cost u b u.payer = face ∧
    net u.division u.failed u.loss v u.payer b u.failed = 0 ∧
    (rest u = 0 → ∀ i, (recovery u).gross i =
      some (if i = u.payer ∨ i = u.failed then 0 else cost u b i)) := by
  obtain ⟨⟨own,refund⟩,bounds⟩ := h.2 v m
  refine ⟨conserved _ _ _ u.within _ h.1,account _ _ _ _ u.within _ _ h.1 own bounds,?_,
    fun r => gross_agrees _ _ _ _ u.other u.within r _ h.1⟩
  rw [net,if_neg u.other,failed_cost _ _ _ _ h.1]
  omega

end Obligations.Audit.BookRecourseCuts
