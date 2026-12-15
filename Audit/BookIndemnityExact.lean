import Audit.BookIndemnityExample
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookSync (history key file freeze)
open BookCaseKey (second)
open BookUnified (solutions firstRecord)

def agrees (x : Option Nat) (m : Nat) := ∀ n, x = some n → m = n

theorem pair_law (d : Int) (prior : Nat) (x y : Option Nat) (f : Allocation) :
    claim d prior x y f ↔ d ∈ solutions [firstRecord] ∧ prior + f "A" + f "B" = 290 ∧
      agrees x (f "A") ∧ agrees y (f "B") := by
  constructor
  · intro h
    obtain ⟨mem,good⟩ := (pair_iff ..).mp h
    have sum := (receipt_sum _ _ _ _ _ h).2.1
    rw [actual_docs] at good
    exact ⟨mem,sum,(good.2.1 _ (.head _)).2,(good.2.1 _ (.tail _ (.head _))).2⟩
  rintro ⟨mem,sum,hx,hy⟩
  apply (pair_iff ..).mpr
  refine ⟨mem,(correspondence ..).mpr ⟨?_,?_,?_⟩⟩
  · rw [actual_docs]
    have l : x.getD 0 ≤ 450 := by
      cases e : x with
      | none => decide
      | some m => have v := hx m e; change m ≤ 450; omega
    have r : y.getD 0 ≤ 450 := by
      cases e : y with
      | none => decide
      | some m => have v := hy m e; change m ≤ 450; omega
    have vl : valid (ledger prior) (left x) := ⟨rfl,rfl,by change prior ≤ 290; omega,Nat.le_refl _,l⟩
    have vr : valid (ledger prior) (right y) := ⟨rfl,rfl,by change prior ≤ 290; omega,Nat.le_refl _,r⟩
    have diff : (left x).body.bank ≠ (right y).body.bank := by
      change ("банк","г","т","поставка","наследник","фонд",(⟨19,3⟩ : Surety.Moment)) ≠
        ("банк","г-2","т","поставка","наследник","фонд",(⟨19,3⟩ : Surety.Moment))
      decide
    have keys : (left x).key ≠ (right y).key := by change "A" ≠ "B"; decide
    simp [clean,Coherent,vl,vr,keys,Ne.symm keys,diff,Ne.symm diff]
  · rw [canonical]
    have fl := (bounds (left x) f (by
      change x.getD 0 ≤ 450
      cases e : x with
      | none => decide
      | some m => have v := hx m e; change m ≤ 450; omega)).mp
      ⟨by change f "A" ≤ 450; omega,hx⟩
    have fr := (bounds (right y) f (by
      change y.getD 0 ≤ 450
      cases e : y with
      | none => decide
      | some m => have v := hy m e; change m ≤ 450; omega)).mp
      ⟨by change f "B" ≤ 450; omega,hy⟩
    intro z h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact fl
    exact fr
  intro p
  by_cases e : "цена" = p
  · subst p
    rw [required,pair_total,pair_total]
    change f "A" + f "B" = min (290 - prior) 900
    omega
  simp [required,canonical,total,left,right,e]

def split (m n : Nat) : Allocation := fun id =>
  if id = "A" then m else if id = "B" then n else 0

theorem criterion (d : Int) (prior : Nat) (x y : Option Nat) :
    (∃ f, claim d prior x y f) ↔ d ∈ solutions [firstRecord] ∧
      ∃ m n, prior + m + n = 290 ∧ agrees x m ∧ agrees y n := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨mem,sum,ax,ay⟩ := (pair_law ..).mp h
    exact ⟨mem,f "A",f "B",sum,ax,ay⟩
  rintro ⟨mem,m,n,sum,ax,ay⟩
  exact ⟨split m n,(pair_law ..).mpr ⟨mem,sum,ax,ay⟩⟩

theorem open_range (d : Int) (prior n : Nat) :
    (∃ f, claim d prior none none f ∧ f "A" = n) ↔
      d ∈ solutions [firstRecord] ∧ prior + n ≤ 290 := by
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨mem,sum,_⟩ := (pair_law ..).mp h
    exact ⟨mem,by omega⟩
  rintro ⟨mem,bound⟩
  exact ⟨split n (290-prior-n),(pair_law ..).mpr ⟨mem,by
    change prior + n + (290-prior-n) = 290
    omega,by simp [agrees],by simp [agrees]⟩,rfl⟩

theorem fixed (d : Int) (prior x y : Nat) :
    (∃ f, claim d prior (some x) (some y) f) ↔
      d ∈ solutions [firstRecord] ∧ prior + x + y = 290 := by
  rw [criterion]
  simp [agrees]

theorem counterexample :
    BookCaseKey.grounded (second 15) (freeze false) key file history 20 ∧
    ¬(∃ f, claim 20 0 (some 290) (some 290) f) ∧
    (∃ f, claim 20 0 (some 140) (some 150) f) ∧
    ¬(∃ f, claim 20 50 (some 140) (some 150) f) ∧
    (∃ f, claim 20 50 (some 140) (some 100) f) := by
  rw [BookCaseKey.document105,BookCaseKey.distinct105,fixed,fixed,fixed,fixed]
  decide

end Obligations.Audit.BookIndemnity
