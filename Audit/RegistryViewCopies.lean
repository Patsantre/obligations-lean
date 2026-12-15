import Audit.RegistryViewProof

namespace Obligations.Audit.RegistryViews
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {G I H R K : Type} {V : K → Type}
variable (u : G → Use H R (I × K) (fun p => V p.2))
  (domain : Assessment H R → Prop) (a : Assessment H R)

def copies (p : G × I) : Use H R K V :=
  ⟨(u p.1).number,(u p.1).args,(u p.1).applies,(u p.1).inputs,
    fun x k => (u p.1).encode x (p.2,k)⟩

def respects (out : RegistryModel.Result (copies u)) :=
  ∀ g i j, out.2 (g,i) = out.2 (g,j)

theorem coherent_iff (i₀ : I) (o : Outcome K V) :
    (∃ locals, Witness (model u domain) a (o,locals)) ↔
      ∃ answers, Witness (RegistryModel.model (copies u) domain) a (o,answers) ∧
        respects u (o,answers) := by
  constructor
  · rintro ⟨locals,w⟩
    have full := (witness u domain a _).mp w
    refine ⟨fun p => locals p.1,⟨?_,?_⟩,fun _ _ _ => rfl⟩
    · rintro ⟨g,i⟩
      refine ⟨fun on => ?_,(full.1 g).2⟩
      obtain ⟨x,hit,possible,fit⟩ := (full.1 g).1 on
      exact ⟨x,hit,possible,fun k => fit (i,k)⟩
    rintro _ _ _ ⟨⟨g,i⟩,n,c,f,rfl,rfl,on,rule,rfl⟩
    obtain ⟨x,hit,q,_⟩ := RegistryModel.projection _ _ _ _ full g on
    exact ⟨x,hit,q.2 n c f rule⟩
  rintro ⟨answers,w,eq⟩
  apply (exact u domain a o).mpr
  intro g on
  obtain ⟨x,h,wit,_⟩ := RegistryModel.projection _ _ _ _ w (g,i₀) on
  refine ⟨x,wit,?_⟩
  intro i k
  obtain ⟨y,e,_,fit⟩ := RegistryModel.projection _ _ _ _ w (g,i) on
  have same : x = y := Option.some.inj (h.symm.trans ((eq g i₀ i).trans e))
  cases same
  exact fit k

def rigid (g : G) := (u g).applies a → ∀ x y,
    Witness (RegistryModel.source u g).model ((u g).inputs a) x →
    Witness (RegistryModel.source u g).model ((u g).inputs a) y →
    (u g).encode x = (u g).encode y

theorem fixed_rigid (valid : ∀ g, validUse (u g) a) (g : G)
    (fixedHere : fixed (u g).number = true) : rigid u a g := by
  intro on x y w v
  obtain ⟨ok,eq⟩ := valid g on
  exact eq x y w v (fixed_same _ fixedHere _ _ _ _ ok w v)

/-- Проверять совпадение полных ответов достаточно у источников,
где возможны различные наблюдаемые строки. -/
theorem reduced (i₀ : I) (o : Outcome K V) (valid : ∀ g, validUse (u g) a) :
    (∃ locals, Witness (model u domain) a (o,locals)) ↔
      ∃ answers, Witness (RegistryModel.model (copies u) domain) a (o,answers) ∧
        ∀ g, fixed (u g).number = false → ∀ i, answers (g,i₀) = answers (g,i) := by
  constructor
  · intro h
    obtain ⟨answers,w,eq⟩ := (coherent_iff u domain a i₀ o).mp h
    exact ⟨answers,w,fun g _ i => eq g i₀ i⟩
  rintro ⟨answers,w,eq⟩
  apply (exact u domain a o).mpr
  intro g on
  obtain ⟨x,h,wit,_⟩ := RegistryModel.projection _ _ _ _ w (g,i₀) on
  refine ⟨x,wit,?_⟩
  intro i k
  obtain ⟨y,e,v,fit⟩ := RegistryModel.projection _ _ _ _ w (g,i) on
  have same : (u g).encode x = (u g).encode y := by
    cases f : fixed (u g).number with
    | true => exact fixed_rigid u a valid g f on x y wit v
    | false =>
      have equal : x = y := Option.some.inj (h.symm.trans ((eq g f i).trans e))
      exact congrArg (u g).encode equal
  rw [same]
  exact fit k

end Obligations.Audit.RegistryViews
