import Audit.BookGroundForce
namespace Obligations.Audit.BookGround
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "A" => Assessment H Unit
local notation "M" => registry refs p (domain scope r)
local notation "L" => label refs p tag r
local notation "Req" => Subtype scope × I
local notation "Sol" => fits refs p tag r scope

def shortest (xs : List (Req)) (k : K) (t : T) (law : V k → Prop) :=
  forces refs p tag r scope xs k t law ∧
  ∀ ys : List (Req), ys.length < xs.length → ∃ w, portion refs p tag r scope ys w ∧ ¬ law (w ⟨.inl k,t⟩)

theorem reduce (k : K) (t : T) (law : V k → Prop)
    (xs : List (Req)) (h : forces refs p tag r scope xs k t law) :
    ∃ ys, shortest refs p tag r scope ys k t law := by
  suffices ∀ n : Nat, ∀ zs : List (Req), zs.length ≤ n → forces refs p tag r scope zs k t law →
      ∃ ys, shortest refs p tag r scope ys k t law from this _ xs (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro zs le g
    exact ⟨zs,g,fun ys m => by omega⟩
  | succ n ih =>
    intro zs le g
    by_cases small : ∃ ys : List (Req), ys.length < zs.length ∧ forces refs p tag r scope ys k t law
    · obtain ⟨ys,l,m⟩ := small
      exact ih ys (by omega) m
    refine ⟨zs,g,?_⟩
    intro ys m
    apply Classical.byContradiction
    intro bad
    exact small ⟨ys,m,fun w u => Classical.byContradiction fun z => bad ⟨w,u,z⟩⟩

theorem essential (k : K) (t : T) (law : V k → Prop) (xs : List (Req))
    (h : shortest refs p tag r scope xs k t law) (l u : List (Req)) (q : Req)
    (e : xs = l ++ q :: u) :
    p.active q.2 q.1.val = true ∧
    ∃ w, portion refs p tag r scope (l ++ u) w ∧ ¬ law (w ⟨.inl k,t⟩) ∧
      ¬ answers refs p tag r q.1.val q.2 w := by
  subst xs
  obtain ⟨w,m,bad⟩ := h.2 (l ++ u) (by simp [List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega)
  have no : ¬ answers refs p tag r q.1.val q.2 w := by
    intro ok
    apply bad
    apply h.1 w
    intro j mem
    have parts (a : List (Req)) : j ∈ a ++ q :: u → j = q ∨ j ∈ a ++ u := by
      induction a with
      | nil => exact List.mem_cons.mp
      | cons x a ih =>
        simp only [List.cons_append,List.mem_cons]
        exact fun g => g.elim (fun eq => .inr (.inl eq)) (fun e => (ih e).imp_right Or.inr)
    rcases parts l mem with rfl|e
    · exact ok
    exact m _ e
  refine ⟨?_,w,m,bad,no⟩
  exact Classical.byContradiction fun off => no fun on => False.elim (off on)
end Obligations.Audit.BookGround
