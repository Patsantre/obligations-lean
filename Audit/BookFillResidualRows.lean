import Audit.BookFillResidual
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
variable (s : Supply Id Party V afterTitle)
variable (left right : Sheet V)
def requiredSheet (y : Sheet V) :=
  y = left ∨ y = right ∨ ∃ j h, j ∈ roots ∧ LocalVariants.fixed j = true ∧
    emits terms xs r (s j h) y

def requiresValue (k : Key ⊕ X) (v : Value V k) :=
  ∃ y, requiredSheet terms xs r s left right y ∧ y k = some v

def bankPair :=
  emits terms xs r (s bank20 need20) left ∧ emits terms xs r (s bank22 need22) right

theorem finite_pairs (ok : allReady terms xs r s) :
    ∃ a b : List (Sheet V), ∀ l u, bankPair terms xs r s l u ↔ l ∈ a ∧ u ∈ b := by
  obtain ⟨a,ha⟩ := finite_emits terms xs r _ (ok bank20 need20 root20)
  obtain ⟨b,hb⟩ := finite_emits terms xs r _ (ok bank22 need22 root22)
  exact ⟨a,b,fun l u => and_congr (ha l).symm (hb u).symm⟩

theorem residual_rows (ok : allReady terms xs r s) (o : Full V) :
    allFit terms xs r s o ↔ ∃ l u, bankPair terms xs r s l u ∧
      ∀ k v, requiresValue terms xs r s l u k v → o k = v := by
  constructor
  · intro test
    obtain ⟨x,w,hx⟩ := test bank20 need20 root20
    obtain ⟨y,v,hy⟩ := test bank22 need22 root22
    refine ⟨_,_,⟨⟨x,w,rfl⟩,⟨y,v,rfl⟩⟩,?_⟩
    rintro k val ⟨z,(rfl|rfl|⟨j,h,root,fixed,hit⟩),e⟩
    · exact hx k val e
    · exact hy k val e
    obtain ⟨t,wt,fit⟩ := test j h root
    have eq := emits_fixed terms xs r _ (ok j h root) fixed hit ⟨t,wt,rfl⟩
    rw [eq] at e
    exact fit k val e
  rintro ⟨l,u,⟨hl,hu⟩,agreement⟩ j h root
  have useSheet (z : Sheet V) (w : emits terms xs r (s j h) z)
      (req : requiredSheet terms xs r s l u z) : fits (s j h) terms xs r o := by
    obtain ⟨t,wt,rfl⟩ := w
    exact ⟨t,wt,fun k val e => agreement k val ⟨_,req,e⟩⟩
  rcases residual_cases j h with fixed | rfl | rfl
  · obtain ⟨t,wt⟩ := (instanceAt j (s j h).src.args).registered.realizable (entry j).proved
      (input (s j h) terms xs r) (ok j h root).1
    exact useSheet _ ⟨t,wt,rfl⟩ (.inr (.inr ⟨j,h,root,fixed,t,wt,rfl⟩))
  · exact useSheet l hl (.inl rfl)
  · exact useSheet u hu (.inr (.inl rfl))

end Obligations.Audit.BookFill
