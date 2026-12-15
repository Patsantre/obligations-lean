import Audit.BookDefenceScope
namespace Obligations.Audit.BookDefence
open PluralObligation
open Account (ExternalEvent)
variable {n face : Nat} {G I : Type}

/-- The same ground ID denotes the same issue across all observations. -/
structure Family (I G : Type) where
  basic : I → Prop
  used : I → G → Prop
  accept : I → Prop
  reject : I → Prop
  confirmed : G → Prop
  excluded : G → Prop

variable (f : Family I G)

def passes (s : G → Prop) (i : I) := f.basic i ∧ ¬ ∃ g, f.used i g ∧ s g

def fits (s : G → Prop) :=
  (∀ g, f.confirmed g → s g) ∧ (∀ g, s g → ¬ f.excluded g) ∧
  (∀ i, f.accept i → passes f s i) ∧ (∀ i, f.reject i → ¬ passes f s i)

def available (g : G) := ¬ f.excluded g ∧ ∀ i, f.accept i → ¬ f.used i g

def constraints :=
  (∀ g, f.confirmed g → available f g) ∧
  (∀ i, f.accept i → f.basic i) ∧
  (∀ i, f.reject i → f.basic i → ∃ g, f.used i g ∧ available f g)

theorem upper (s : G → Prop) (h : fits f s) (g : G) (hg : s g) : available f g :=
  ⟨h.2.1 g hg,fun i hi u => (h.2.2.1 i hi).2 ⟨g,u,hg⟩⟩

theorem maximal (h : constraints f) : fits f (available f) := by
  refine ⟨h.1,fun _ u => u.1,?_,?_⟩
  · intro i p
    refine ⟨h.2.1 i p,?_⟩
    rintro ⟨g,u,v⟩
    exact v.2 i p u
  exact fun i r x => x.2 (h.2.2 i r x.1)

theorem feasible (s : G → Prop) (h : fits f s) : constraints f := by
  refine ⟨fun g u => upper f s h g (h.1 g u),fun i p => (h.2.2.1 i p).1,?_⟩
  intro i r b
  have x := Classical.byContradiction (fun q => h.2.2.2 i r ⟨b,q⟩)
  obtain ⟨g,u,v⟩ := x
  exact ⟨g,u,upper f s h g v⟩

theorem family_iff : (∃ s, fits f s) ↔ constraints f :=
  ⟨fun ⟨s,h⟩ => feasible f s h,fun h => ⟨_,maximal f h⟩⟩

theorem possible_ground (g : G) :
    (∃ s, fits f s ∧ s g) ↔ constraints f ∧ available f g :=
  ⟨fun ⟨s,h,u⟩ => ⟨feasible f s h,upper f s h g u⟩,
   fun ⟨h,u⟩ => ⟨_,maximal f h,u⟩⟩

theorem needed (h : constraints f) (g : G) :
    (∀ s, fits f s → s g) ↔ f.confirmed g ∨
      ∃ i, f.reject i ∧ f.basic i ∧ ∀ k, f.used i k → available f k → k = g := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro neg
    let s := fun k => available f k ∧ k ≠ g
    have model : fits f s := by
      refine ⟨fun k hk => ⟨h.1 k hk,fun e => neg (.inl (e ▸ hk))⟩,fun _ u => u.1.1,?_,?_⟩
      · intro i p
        refine ⟨h.2.1 i p,?_⟩
        rintro ⟨k,u,v⟩
        exact v.1.2 i p u
      intro i r x
      exact neg (.inr ⟨i,r,x.1,fun k u v => Classical.byContradiction
        (fun ne => x.2 ⟨k,u,v,ne⟩)⟩)
    exact (all s model).2 rfl
  rintro (hc|⟨i,r,b,e⟩) s m
  · exact m.1 _ hc
  apply Classical.byContradiction
  intro bad
  apply m.2.2.2 i r
  refine ⟨b,?_⟩
  rintro ⟨k,u,v⟩
  exact bad (e k u (upper f s m k v) ▸ v)

end Obligations.Audit.BookDefence
