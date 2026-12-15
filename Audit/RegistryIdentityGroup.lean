import Audit.RegistryIdentityProof

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)
variable [DecidableEq C] [DecidableEq E] (ids : List I) (all : ∀ i, i ∈ ids)
  (valid : ∀ i, validUse (row refs d i) a)

def present (s : Slot refs) :=
  ids.any fun i => decide (index refs i = s) && d.active i a

theorem present_iff (s : Slot refs) :
    present refs d a ids s = true ↔ used refs d a s := by
  simp only [present,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,all,true_and,used]

def write (s : Slot refs) (x : Answer refs d s) : Report (I × K) (fun p => V p.2) :=
  fun p => if h : index refs p.1 = s then
    if d.active p.1 a then d.write p.1 (h.symm ▸ x) p.2 else none
    else none

def bundle (s : Slot refs) : Use H R (I × K) (fun p => V p.2) :=
  ⟨number refs s,d.args s,fun t => present refs d t ids s = true,
    fun t => inputs refs d t s,write refs d a s⟩

instance active (s : Slot refs) : Decidable ((bundle refs d a ids s).applies a) :=
  inferInstanceAs (Decidable (present refs d a ids s = true))

theorem groupedValid (s : Slot refs) : validUse (bundle refs d a ids s) a := by
  intro on
  obtain ⟨i,e,h⟩ := (present_iff refs d a ids all s).mp on
  have admissible : (localAt refs d s).model.admissible (inputs refs d a s) := by
    subst s
    exact (valid i h).1
  refine ⟨admissible,?_⟩
  clear e
  intro x y w v same
  funext p
  change write refs d a s x p = write refs d a s y p
  unfold write
  by_cases eq : index refs p.1 = s
  · subst s
    by_cases yes : d.active p.1 a = true
    · simp [yes]; exact congrFun ((valid p.1 yes).2 x y w v same) p.2
    simp [yes]
  simp [eq]

theorem fits (s : Slot refs) (x : Answer refs d s) (o : Outcome K V) :
    extendsReport (RegistryViews.repeatFields o) (write refs d a s x) ↔
      ∀ i (eq : index refs i = s), d.active i a = true →
        extendsReport o (d.write i (eq.symm ▸ x)) := by
  constructor
  · intro fit i eq on k v h
    apply fit (i,k) v
    simpa only [write,dif_pos eq,if_pos on] using h
  rintro hs ⟨i,k⟩ v hit
  simp only [write] at hit
  split at hit <;> try contradiction
  rename_i eq
  split at hit <;> try contradiction
  rename_i on
  exact hs i eq on k v hit

theorem equivalent (o : Outcome K V) :
    (∃ locals, Witness (RegistryViews.model (V := V) (bundle refs d a ids) domain) a (o,locals)) ↔
      ∃ answers, Witness (model refs d domain) a (o,answers) := by
  rw [RegistryViews.exact,exact]
  constructor
  · intro rows s on
    obtain ⟨x,q,h⟩ := rows s ((present_iff _ _ _ _ all s).mpr on)
    exact ⟨x,q,(fits refs d a s x o).mp (fun p => h p.1 p.2)⟩
  intro common s on
  obtain ⟨x,q,fit⟩ := common s ((present_iff _ _ _ _ all s).mp on)
  exact ⟨x,q,fun i k => (fits refs d a s x o).mpr fit (i,k)⟩

end Obligations.Audit.RegistryIdentity
