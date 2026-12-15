import Init
namespace Obligations.Audit.FiniteConsistency

variable {X : Type}
abbrev Family (X : Type) := X → Prop
def Sub (a b : Family X) := ∀ x, a x → b x
def join (D : Family (Family X)) : Family X := fun x => ∃ a, D a ∧ a x
theorem Sub.trans {a b c : Family X} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun x m => k x (h x m)

variable (step : Family X → Family X)
inductive Tower : Family X → Prop where
  | next {a} : Tower a → Tower (step a)
  | sup (D : Family (Family X)) : (∀ a, D a → Tower a) → Tower (join D)

def Cut (a : Family X) := ∀ b, Tower step b → Sub b a ∨ Sub (step a) b

theorem makeCut (a : Family X) (ta : Tower step a) (inc : ∀ b, Sub b (step b))
    (prev : ∀ b, Tower step b → Sub b a → ¬Sub a b → Cut step b) : Cut step a := by
  intro b h
  induction h with
  | @next b hb ih =>
    rcases ih with k|k
    · by_cases eq : Sub a b
      · have same : a = b := funext fun i => propext ⟨eq i,k i⟩
        subst b
        exact .inr (fun _ m => m)
      exact .inl ((prev b hb k eq a ta).resolve_left eq)
    · exact .inr (k.trans (inc b))
  | sup D _ ih =>
    by_cases h : ∀ b, D b → Sub b a
    · exact .inl (by rintro x ⟨b,m,n⟩; exact h b m x n)
    right
    apply Classical.byContradiction
    intro bad
    exact h fun b m => (ih b m).resolve_right (fun k => bad (fun x n => ⟨b,m,k x n⟩))

theorem ordered (inc : ∀ b, Sub b (step b)) (a : Family X) (h : Tower step a) :
    ∀ b, Tower step b → Sub b a → Cut step b := by
  induction h with
  | @next a ha ih =>
    intro b hb h
    apply makeCut step b hb inc
    intro c hc _ n
    exact ih c hc ((ih a ha (fun _ m => m) c hc).resolve_right (fun l => n (h.trans l)))
  | sup D members ih =>
    intro b hb h
    apply makeCut step b hb inc
    intro c hc _ n
    apply Classical.byContradiction
    intro bad
    apply n
    intro x m
    obtain ⟨d,hd,j⟩ := h x m
    have e := ih d hd d (members d hd) (fun _ w => w) c hc
    exact (inc d).trans (e.resolve_left (fun f => bad (ih d hd c hc f))) x j

theorem chain (inc : ∀ b, Sub b (step b)) {a b : Family X} (ha : Tower step a)
    (hb : Tower step b) : Sub b a ∨ Sub a b :=
  (ordered step inc a ha a ha (fun _ m => m) b hb).imp_right ((inc a).trans)

theorem top : ∃ a, Tower step a ∧ Sub (step a) a := by
  have t := Tower.sup (step := step) (Tower step) (fun _ m => m)
  exact ⟨_,t,fun _ m => ⟨_,Tower.next t,m⟩⟩

end Obligations.Audit.FiniteConsistency
