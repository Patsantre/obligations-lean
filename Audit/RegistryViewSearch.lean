import Audit.RegistryViews

namespace Obligations.Audit.RegistryViews
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {G I H R K : Type} {V : K → Type}

def cross (xs : List G) (ys : List I) := xs.bind fun g => ys.map fun i => (g,i)

theorem covered (xs : List G) (ys : List I) (cx : ∀ g, g ∈ xs) (cy : ∀ i, i ∈ ys)
    (p : G × I) : p ∈ cross xs ys :=
  (member_bind ..).mpr ⟨p.1,cx _,List.mem_map.mpr ⟨p.2,cy _,rfl⟩⟩

variable (u : G → Use H R (I × K) (fun p => V p.2))
  (domain : Assessment H R → Prop) (a : Assessment H R)
variable [∀ g, Decidable ((u g).applies a)] (seed : ∀ g, Evidence (u g) a)
  [DecidableEq G] [∀ k, DecidableEq (V k)]
  (groups : List G) (views : List I) (keys : List K)
  (cover : ∀ g, g ∈ groups) (allViews : ∀ i, i ∈ views) (fields : ∀ k, k ∈ keys)
  (valid : ∀ g, validUse (u g) a) (fallback : Outcome K V)

def trial (rs : Rows G I K V) :=
  if RegistryBranches.compatible (cross groups views) keys (flatten rs) then some rs else none

def search :=
  scan (fun g => lines (u g) a (seed g)) (trial groups views keys) groups (fun _ _ => none)

def fits (rs : Rows G I K V) :=
  (∀ g, rs g ∈ lines (u g) a (seed g)) ∧ ∃ o, ∀ p, extendsReport o (flatten rs p)

theorem found (rs : Rows G I K V) (hit : search u a seed groups views keys = some rs) :
    fits u a seed rs := by
  obtain ⟨r,m,_,test⟩ := scan_ok _ _ _ _ _ hit
  unfold trial at test
  split at test <;> try contradiction
  rename_i pass
  cases test
  exact ⟨fun g => m g (cover g),(compatible_iff _ _ (covered _ _ cover allViews)
    fields fallback _).mp pass⟩

theorem search_iff :
    (search u a seed groups views keys).isSome = true ↔ ∃ rs, fits u a seed rs := by
  constructor
  · cases h : search u a seed groups views keys with
    | none => intro h; contradiction
    | some r => exact fun _ => ⟨r,found u a seed groups views keys cover allViews fields fallback r h⟩
  rintro ⟨rs,m,shared⟩
  apply (scan_iff _ _ _ _).mpr
  refine ⟨rs,fun g _ => m g,fun g no => False.elim (no (cover g)),?_⟩
  have pass := (compatible_iff _ _ (covered _ _ cover allViews) fields fallback (flatten rs)).mpr shared
  simp [trial,pass]

def recover (rs : Rows G I K V) : Result u :=
  (PathWitness.complete fallback (RegistryWitness.merge (cross groups views) (flatten rs)),
   fun g => RegistryWitness.recover (cross views keys) (u g) a (seed g) (rs g))

theorem recovered (rs : Rows G I K V) (h : fits u a seed rs) :
    let out := recover u a seed groups views keys fallback rs
    Witness (model u domain) a out ∧ record u (expand u out) = rs := by
  let out := recover u a seed groups views keys fallback rs
  obtain ⟨o,all⟩ := h.2
  have fit (g : G) : extendsReport (repeatFields out.1) (rs g) := by
    rintro ⟨i,k⟩ v hit
    have read := (RegistryWitness.merge_exact (cross groups views) (flatten rs)
      (covered _ _ cover allViews) o all k v).mpr ⟨(g,i),hit⟩
    change PathWitness.complete fallback (RegistryWitness.merge _ (flatten rs)) k = v
    simp [PathWitness.complete,read]
  have ok (g) := localResult (u g) a (seed g) (cross views keys)
    (covered _ _ allViews fields) (valid g) (rs g) (h.1 g)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro g
    refine ⟨fun on => ?_,fun off => ((ok g).2 off).1⟩
    obtain ⟨x,hit,w,eq⟩ := (ok g).1 on
    exact ⟨x,hit,w.1,by rw [eq]; exact fit g⟩
  · rintro _ _ _ ⟨g,n,c,f,rfl,rfl,on,rule,rfl⟩
    obtain ⟨x,hit,w,_⟩ := (ok g).1 on
    exact ⟨x,hit,w.2 n c f rule⟩
  funext g
  change record u (expand u out) g = rs g
  unfold record
  by_cases on : (u g).applies a
  · obtain ⟨x,hit,_,eq⟩ := (ok g).1 on
    have read : (expand u out).2 g = some x := hit
    rw [read]
    exact eq
  have read : (expand u out).2 g = none := ((ok g).2 on).1
  rw [read]
  exact ((ok g).2 on).2.symm

end Obligations.Audit.RegistryViews
