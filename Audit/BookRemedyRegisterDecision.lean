import Audit.BookRemedyRegisterTogether
namespace Obligations.Audit.BookRemedyRegister
open BookRemedies
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Goods) (a : Account) (pre mid post : Mail)

def feasible := ∃ ys, Reorder mid ys ∧
  archive (pre ++ ys ++ post) part objected intact yes seq delta f g a

def accountOK := a.accept == (account f).accept && a.lossDue == (account f).lossDue &&
  a.credited == (account f).credited

theorem accountCorrect : accountOK f a = true ↔ a = account f := by
  unfold accountOK
  generalize account f = b
  cases a
  cases b
  simp [and_assoc]

def base := decide (0 ≤ delta ∧ delta ≤ 30) && f.claimForCorrection && accountOK f a

def possible := base delta f a && (outcomes pre mid post).any (fun item => item == g)
def uniform := base delta f a && (outcomes pre mid post).all (fun item => item == g)

theorem some105 : possible delta f g a pre mid post = true ↔
    feasible part objected intact yes seq delta f g a pre mid post := by
  simp only [possible,base,Bool.and_eq_true,decide_eq_true_eq,accountCorrect,
    List.any_eq_true,beq_iff_eq,options,feasible,exact105]
  constructor
  · rintro ⟨⟨⟨b,c⟩,k⟩,_,⟨ys,r,e⟩,rfl⟩
    exact ⟨ys,r,b,e,c,k⟩
  rintro ⟨ys,r,b,e,c,k⟩
  exact ⟨⟨⟨b,c⟩,k⟩,g,⟨ys,r,e⟩,rfl⟩

theorem every105 : uniform delta f g a pre mid post = true ↔
    common part objected intact yes seq delta f g a pre mid post := by
  rw [allOrders]
  simp only [uniform,base,Bool.and_eq_true,decide_eq_true_eq,accountCorrect,
    List.all_eq_true,beq_iff_eq,options,exact105]
  constructor
  · rintro ⟨⟨⟨b,c⟩,k⟩,h⟩ ys r
    exact ⟨b,(h _ ⟨ys,r,rfl⟩).symm,c,k⟩
  intro h
  obtain ⟨b,_,c,k⟩ := h mid (.keep _)
  refine ⟨⟨⟨b,c⟩,k⟩,?_⟩
  rintro _ ⟨ys,r,rfl⟩
  exact (h ys r).2.1.symm

theorem different105 :
    (∃ g h, feasible part objected intact yes seq delta f g a pre mid post ∧
      feasible part objected intact yes seq delta f h a pre mid post ∧ g ≠ h) ↔
    base delta f a = true ∧ first remedies pre = none ∧
      ∃ n ∈ mid, ∃ m ∈ mid, eligible remedies n ∧ eligible remedies m ∧ n.item ≠ m.item := by
  rw [← uncertain]
  simp only [← some105,possible,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨g,h,⟨b,_,p,rfl⟩,⟨_,_,q,rfl⟩,ne⟩
    exact ⟨b,_,p,_,q,ne⟩
  rintro ⟨b,g,p,h,q,ne⟩
  exact ⟨g,h,⟨b,g,p,rfl⟩,⟨b,h,q,rfl⟩,ne⟩

/-- Вне предпосылок, отклонено, возможно, единая ведомость. -/
def verdict : Nat :=
  if !f.claimForCorrection then 0
  else if uniform delta f g a pre mid post then 3
  else if possible delta f g a pre mid post then 2 else 1

theorem verdict105 :
    (verdict delta f g a pre mid post = 0 ↔ f.claimForCorrection = false) ∧
    (verdict delta f g a pre mid post = 1 ↔ f.claimForCorrection = true ∧
      ¬ feasible part objected intact yes seq delta f g a pre mid post) ∧
    (verdict delta f g a pre mid post = 2 ↔ feasible part objected intact yes seq delta f g a pre mid post ∧
      ¬ common part objected intact yes seq delta f g a pre mid post) ∧
    (verdict delta f g a pre mid post = 3 ↔ common part objected intact yes seq delta f g a pre mid post) := by
  have h : uniform delta f g a pre mid post = true → possible delta f g a pre mid post = true := by
    simp only [uniform,possible,Bool.and_eq_true,List.any_eq_true,List.all_eq_true]
    exact fun ⟨b,all⟩ => ⟨b,_,inhabited pre mid post,all _ (inhabited pre mid post)⟩
  have c : possible delta f g a pre mid post = true → f.claimForCorrection = true := by
    simp only [possible,base,Bool.and_eq_true]
    exact fun v => v.1.1.2
  simp only [← some105,← every105,verdict]
  cases h₁ : f.claimForCorrection <;> cases h₂ : uniform delta f g a pre mid post <;>
    cases h₃ : possible delta f g a pre mid post <;> simp_all

end Obligations.Audit.BookRemedyRegister
