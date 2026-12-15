import Audit.BookRefundUnion
namespace Obligations.Audit.BookRefund
open BookUndue BookApportion
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure File where
  t : Transfer
  p : Proof
  variants : List (List Row)

variable (cut seen : Moment) (os : Sources) (ws : List Wire)

def choices (f : File) :=
  f.variants.map (fun rs => Case.mk f.t f.p rs (f.p.portion - total ((through f.t cut rs).toOption.getD [])))

def candidates : List File → List (List Case)
  | [] => [[]]
  | f::fs => (choices cut f).bind (fun c => (candidates fs).map (List.cons c))

def represents (f : File) (c : Case) :=
  c.t = f.t ∧ c.p = f.p ∧ c.journal ∈ f.variants

def aligned : List File → List Case → Prop
  | [],[] => True
  | f::fs,c::cs => represents f c ∧ aligned fs cs
  | _,_ => False

theorem choice_exact (f : File) (c : Case) (h : approved cut seen os c) :
    c ∈ choices cut f ↔ represents f c := by
  rw [choices,List.mem_map]
  constructor
  · rintro ⟨rs,m,rfl⟩
    exact ⟨rfl,rfl,m⟩
  obtain ⟨t,p,rs,n⟩ := c
  have eq := (actual_exact _ _ _ _ h).2.2
  rintro ⟨rfl,rfl,m⟩
  refine ⟨rs,m,?_⟩
  change total ((through f.t cut rs).toOption.getD []) + n = f.p.portion at eq
  have e : f.p.portion - total ((through f.t cut rs).toOption.getD []) = n := by omega
  simp only [e]

theorem bind_mem {A B : Type} (xs : List A) (f : A → List B) (b : B) :
    b ∈ xs.bind f ↔ ∃ a ∈ xs, b ∈ f a := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    change b ∈ f x ++ xs.bind f ↔ _
    rw [ChoiceLossBook.mem_append,ih]
    constructor
    · rintro (h|⟨a,m,h⟩)
      · exact ⟨x,.head _,h⟩
      exact ⟨a,.tail _ m,h⟩
    rintro ⟨a,m,h⟩
    cases m with
    | head => exact .inl h
    | tail _ t => exact .inr ⟨_,t,h⟩

def solve (fs : List File) :=
  (candidates cut fs).filter (fun cs => audit cut seen os cs ws)

theorem solve_exact (fs : List File) (cs : List Case) :
    cs ∈ solve cut seen os ws fs ↔ aligned fs cs ∧ backed cut seen os cs ws := by
  rw [solve,List.mem_filter,audit_exact]
  suffices step : (∀ c ∈ cs, approved cut seen os c) →
      (cs ∈ candidates cut fs ↔ aligned fs cs) from
    ⟨fun h => ⟨(step (fun c m => (h.2.2.2.1 c m).1)).mp h.1,h.2⟩,
     fun h => ⟨(step (fun c m => (h.2.2.2.1 c m).1)).mpr h.1,h.2⟩⟩
  induction fs generalizing cs with
  | nil => cases cs <;> simp [aligned,candidates]
  | cons f fs ih =>
    intro ok
    cases cs with
    | nil => simp [candidates,aligned,bind_mem]
    | cons c cs =>
      rw [candidates,bind_mem,aligned,← choice_exact _ _ _ f c (ok _ (.head _)),
        ← ih cs (fun d m => ok d (.tail _ m))]
      simp

end Obligations.Audit.BookRefund
