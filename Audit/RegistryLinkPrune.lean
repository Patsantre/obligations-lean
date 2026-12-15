import Audit.RegistryLinkProof

namespace Obligations.Audit.RegistryLinks
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryBranches RegistryExtension
variable {H R K I : Type} {V : K → Type}

variable {E : Type} [DecidableEq E] (good : List E → Bool)

def dropLink (e : E) (xs : List E) := xs.filter fun x => decide (x ≠ e)
def prune : List E → List E → List E
  | [],xs => xs
  | e::todo,xs =>
    let ys := dropLink e xs
    prune todo (if good ys then ys else xs)

theorem dropped (e x : E) (xs : List E) :
    x ∈ dropLink e xs ↔ x ∈ xs ∧ x ≠ e := by simp only [dropLink,List.mem_filter,decide_eq_true_eq]

theorem prune_ok (mono : ∀ xs ys, (∀ x ∈ xs, x ∈ ys) → good xs = true → good ys = true)
    (todo xs : List E) (ok : good xs = true) :
    let zs := prune good todo xs
    (∀ x ∈ zs, x ∈ xs) ∧ good zs = true ∧
      ∀ e ∈ todo, e ∈ zs → good (dropLink e zs) ≠ true := by
  induction todo generalizing xs with
  | nil => exact ⟨fun _ h => h,ok,by simp⟩
  | cons e todo ih =>
    simp only [prune]
    split
    · rename_i yes
      obtain ⟨sub,pass,essential⟩ := ih _ yes
      refine ⟨fun x m => ((dropped ..).mp (sub x m)).1,pass,?_⟩
      intro x m kept
      rcases List.mem_cons.mp m with rfl|later
      · exact False.elim (((dropped ..).mp (sub _ kept)).2 rfl)
      exact essential x later kept
    rename_i no
    obtain ⟨sub,pass,essential⟩ := ih xs ok
    refine ⟨sub,pass,?_⟩
    intro x m kept
    rcases List.mem_cons.mp m with rfl|later
    · intro better
      apply no
      refine mono _ _ ?_ better
      intro y h
      obtain ⟨mem,ne⟩ := (dropped ..).mp h
      exact (dropped ..).mpr ⟨sub y mem,ne⟩
    exact essential x later kept

variable [DecidableEq I] [∀ k, DecidableEq (V k)]
  (menu : I → List (Report K V)) (ids : List I) (keys : List K)
  (edges : List (Link I K)) (covers : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)

variable [DecidableEq K] (fallback : Outcome K V)

def checkLinks (es : List (Link I K)) := (audit menu ids keys es).isNone

def reduce :=
  let all := pairs ids keys
  prune (checkLinks menu ids keys) all all

theorem checked : checkLinks menu ids keys edges = true ↔ sufficient menu edges := by
  rw [← exact menu ids keys edges covers fields fallback]
  unfold checkLinks
  cases audit menu ids keys edges <;> simp

theorem minimal :
    let es := reduce menu ids keys
    sufficient menu es ∧ ∀ e ∈ es, ∃ rs bad,
      audit menu ids keys (dropLink e es) = some (rs,bad) := by
  have eq (es) := checked menu ids keys es covers fields fallback
  have mono : ∀ xs ys, (∀ x ∈ xs, x ∈ ys) →
      checkLinks menu ids keys xs = true → checkLinks menu ids keys ys = true := by
    intro xs ys sub h
    apply (eq ys).mpr
    intro rs m pass
    exact (eq xs).mp h rs m (List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp pass _ (sub x hx))
  have start := (eq (pairs ids keys)).mpr fun rs _ => complete rs ids keys covers fields fallback
  obtain ⟨sub,ok,essential⟩ := prune_ok _ mono (pairs ids keys) _ start
  refine ⟨(eq _).mp ok,?_⟩
  intro e m
  have no := essential e (sub _ m) m
  unfold checkLinks at no
  unfold reduce
  cases h : audit menu ids keys (dropLink e (prune (checkLinks menu ids keys)
      (pairs ids keys) (pairs ids keys))) with
  | none => exact False.elim (no (congrArg Option.isNone h))
  | some p => exact ⟨p.1,p.2,rfl⟩

end Obligations.Audit.RegistryLinks
