import Audit.BookPropagationLimit
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}

abbrev Merge (K : Type) (V : K → Type) := ∀ k, V k → V k → V k
def combineBy (op : Merge K V) (x y : Outcome K V) : Outcome K V :=
  fun k => op k (x k) (y k)

structure Preference (K : Type) (V : K → Type) where
  op : Merge K V
  select : ∀ k (u v : V k), op k u v = u ∨ op k u v = v
  least : ∀ k (p : V k → Prop), (∃ x, p x) → ∃ x, p x ∧
    ∀ y, p y → op k x y = x ∧ op k y x = x

variable (rows : I → List (Report K V))

variable (pref : Preference K V)
def closed := ∀ i x y, fits rows i x → fits rows i y → inside rows x → inside rows y →
  fits rows i (combineBy pref.op x y)

def refines (op : Merge K V) (x y z : Report K V) :=
  ∀ k v, z k = some v → ∃ u w, x k = some u ∧ y k = some w ∧ op k u w = v

def pairs := ∀ i x, x ∈ rows i → respects (survives rows) x →
  ∀ y ∈ rows i, respects (survives rows) y → ∃ z ∈ rows i, refines pref.op x y z

theorem closed_of_pairs (ok : pairs rows pref) : closed rows pref := by
  rintro i x y ⟨l,hl,el⟩ ⟨r,hr,er⟩ hx hy
  obtain ⟨z,hz,hit⟩ := ok i l hl (fun k v e => el k v e ▸ hx k)
    r hr (fun k v e => er k v e ▸ hy k)
  refine ⟨z,hz,?_⟩
  intro k v hv
  obtain ⟨u,w,a,b,c⟩ := hit k v hv
  unfold combineBy
  rw [el k u a,er k w b,c]

theorem solve (fallback : Outcome K V) (pass : live rows) (closure : closed rows pref) :
    ∃ o, (∀ i, fits rows i o) ∧ ∀ z, inside rows z → combineBy pref.op o z = o := by
  have pick (k) := pref.least k (survives rows k) (inhabited rows fallback pass k)
  let o := fun k => Classical.choose (pick k)
  have spec (k) := Classical.choose_spec (pick k)
  have ok : inside rows o := fun k => (spec k).1
  refine ⟨o,?_,fun z hz => funext fun k => ((spec k).2 _ (hz k)).1⟩
  intro i
  have finite (ks : List K) : ∃ z, fits rows i z ∧ inside rows z ∧ ∀ k ∈ ks, z k = o k := by
    induction ks with
    | nil =>
      obtain ⟨x,hit,hx⟩ := live_row rows pass i
      let z : Outcome K V := fun j => (x j).getD (o j)
      refine ⟨z,⟨x,hit,fun j v hv => by simp [z,hv]⟩,?_,by simp⟩
      intro j
      cases h : x j with
      | none => simpa [z,h] using ok j
      | some v => simpa [z,h] using hx j v h
    | cons k ks ih =>
      obtain ⟨x,hx,ax,fix⟩ := ih
      obtain ⟨y,hy,ay,hit⟩ := realize_value rows o ok i k
      refine ⟨combineBy pref.op x y,closure i x y hx hy ax ay,?_,?_⟩
      · intro j
        unfold combineBy
        rcases pref.select j (x j) (y j) with eq | eq <;> rw [eq]
        · exact ax j
        exact ay j
      intro j mem
      unfold combineBy
      rcases List.mem_cons.mp mem with rfl | m
      · rw [hit]; exact ((spec _).2 _ (ax _)).2
      rw [fix j m]
      exact ((spec j).2 _ (ay j)).1
  apply finite_agreement (rows i) o
  intro ks
  obtain ⟨z,⟨x,hx,e⟩,_,eq⟩ := finite ks
  exact ⟨x,hx,fun k h v hv => (eq k h).symm.trans (e k v hv)⟩

end Obligations.Audit.BookPropagation
