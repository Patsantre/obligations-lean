import Audit.CreditMoneyScan

namespace Obligations.Audit.CreditMoneyComplete
open CreditMoneyCatalog CreditMoneyScan CreditMoneyVersions CreditMoneyReplay
open CreditMoneyHistory Discharge
variable {P : Type} [DecidableEq P]

def get (x : Slice P) (k : Key P) (ok : Nonempty (Entry x k)) : Entry x k :=
  match h : CreditMoneyScan.read x k with
  | .ok e => e
  | .error _ => False.elim (by
      obtain ⟨e⟩ := ok
      rw [returns x k e] at h
      contradiction)

def key (ks : List (Key P)) (i : Index ks) := i.val

def build (ks : List (Key P)) (x : Slice P)
    (ok : ∀ k ∈ ks, Nonempty (Entry x k)) : Version (key ks) :=
  ⟨x.book,⟨x.time,x.posts,x.law,
    fun i => (get x i.val (ok _ i.property)).val,
    fun i => (get x i.val (ok _ i.property)).property⟩⟩

def ready (ks : List (Key P)) (xs : List (Slice P)) :=
  ∀ x ∈ xs, ∀ k ∈ ks, Nonempty (Entry x k)

def buildAll (ks : List (Key P)) :
    (xs : List (Slice P)) → ready ks xs → List (Version (key ks))
  | [],_ => []
  | x::xs,h => build ks x (h _ (.head _)) ::
      buildAll ks xs (fun y m => h y (.tail _ m))

def raw {I : Type} {ks : I → Key P} (v : Version ks) : Slice P :=
  ⟨v.book,v.frame.time,v.frame.posts,v.frame.law⟩

theorem preserves (ks : List (Key P)) (xs : List (Slice P)) (ok : ready ks xs) :
    (buildAll ks xs ok).map raw = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [buildAll,List.map_cons]
    exact congrArg (x :: ·) (ih _)

theorem exact (xs : List (Slice P)) :
    scan xs = none ↔ ∃ vs : List (Version (key (keys xs))), vs.map raw = xs := by
  constructor
  · intro h
    exact ⟨_,preserves (keys xs) xs ((complete xs).mp h)⟩
  rintro ⟨vs,e⟩
  apply (complete xs).mpr
  intro x m k hk
  rw [← e] at m
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
  exact ⟨⟨v.frame.rows ⟨k,hk⟩,v.frame.same _⟩⟩

theorem found (x : Slice P) (r : Row x.book x.time x.posts) :
    r.key ∈ references x.book x.posts := by
  obtain ⟨d,h⟩ := duty x r.key ⟨r,rfl⟩
  have m : d ∈ x.book.duties.filter (·.target == r.key) := by rw [h]; exact .head _
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  exact (member ..).mpr (.inl ⟨d,a,by simpa using b⟩)

theorem exhaustive (xs : List (Slice P)) (x : Slice P) (m : x ∈ xs)
    (ok : ready (keys xs) xs) (r : Row x.book x.time x.posts) :
    ∃ i ∈ ids (keys xs), (build (keys xs) x (ok x m)).frame.rows i = r ∧
      ∀ j, (build (keys xs) x (ok x m)).frame.rows j = r → j = i := by
  let i : Index (keys xs) := ⟨r.key,(covered ..).mpr ⟨x,m,found x r⟩⟩
  let y := build (keys xs) x (ok x m)
  refine ⟨i,CreditMoneyCatalog.all _ _,sameKey _ _ _ _ _ (y.frame.same i),?_⟩
  intro j eq
  apply Subtype.eq
  exact (y.frame.same j).symm.trans (congrArg (fun q : Row x.book x.time x.posts => q.key) eq)

end Obligations.Audit.CreditMoneyComplete
