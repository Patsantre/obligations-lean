import Audit.BookForestCut
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false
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
local notation "Sol" => BookGround.fits refs p tag r scope

open BookGround
local notation "Vld" => ∀ b, scope b → validAt refs p b r
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Cert" => certified refs p tag r scope

local notation "KeyD" => BookCoherence.Key refs p T
local notation "Cell" => fun k : KeyD => IdentityCompact.Cell refs (data refs p) k.1

local notation "Ask" => fun q : Req => answers refs p tag r q.1.val q.2
local notation "Src" => BookOptionCover.keyOf refs p tag r scope
variable {Q : Type} (f : Forest Q) (bag : Q → (Subtype scope × I) → Prop) (uses : Q → BookCoherence.Key refs p T → Prop)
local notation "Rule" => fun i w => ∀ q, bag i q → (Ask) q w

local notation "Top" => roots (V := Cell) f (Rule) uses
local notation "Inc" => includes refs p tag r scope bag uses

theorem bounded (inh : ∃ b, scope b) (on : Active) (v : Vld) (base : W)
    (cover : ∀ q, ∃ i, bag i q) (inc : Inc)
    (paths : connected f uses) (d : Nat) (bound : ∀ i, f.level i ≤ d) :
    Cert ↔ Top d := by
  rw [BookGround.exact _ _ _ _ _ inh on]
  constructor
  · rintro ⟨_,x,h⟩ i _
    exact ⟨x,survives (V := Cell) f (Rule) uses x (fun _ q _ => h _ q.1.property q.2) d i⟩
  intro top
  obtain ⟨w,h⟩ := assemble (V := Cell) f (Rule) uses d paths
    (localized refs p tag r scope bag uses inc) base top
  refine ⟨v,w,?_⟩
  intro b hb j
  obtain ⟨i,m⟩ := cover (⟨b,hb⟩,j)
  exact h i (bound i) _ m

theorem unbounded (inh : ∃ b, scope b) (on : Active) (v : Vld) (base : W)
    (cover : ∀ q, ∃ i, bag i q) (inc : Inc)
    (paths : connected f uses) :
    Cert ↔ ∀ d, Top d := by
  rw [BookGround.exact _ _ _ _ _ inh on]
  constructor
  · rintro ⟨_,x,h⟩ d i _
    exact ⟨x,survives (V := Cell) f (Rule) uses x (fun _ q _ => h _ q.1.property q.2) d i⟩
  intro top
  apply (BookCoherence.compact ..).mpr
  refine ⟨v,?_⟩
  intro xs
  have depth : ∃ n, ∀ q ∈ xs, ∃ i, f.level i ≤ n ∧ bag i q := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons q xs ih =>
      obtain ⟨n,h⟩ := ih
      obtain ⟨i,m⟩ := cover q
      refine ⟨max n (f.level i),?_⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl|e
      · exact ⟨i,Nat.le_max_right ..,m⟩
      obtain ⟨k,le,b⟩ := h j e
      exact ⟨k,Nat.le_trans le (Nat.le_max_left ..),b⟩
  obtain ⟨n,g⟩ := depth
  obtain ⟨w,h⟩ := assemble (V := Cell) f (Rule) uses n paths
    (localized refs p tag r scope bag uses inc) base (top n)
  refine ⟨w,?_⟩
  intro q m
  obtain ⟨i,le,l⟩ := g q m
  exact h i le q l

end Obligations.Audit.BookForest
