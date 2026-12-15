import Audit.MoveInventory

namespace Obligations.Audit.MoveTrail
open ClaimTransfer MoveHead MoveSchedule FileFlow MoveInventory
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
variable (c : Series String P I) (s : Data P)

def once {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ once xs

inductive Path : String → String → Prop where
  | edge {i j} : parent c j = some i → Path i j
  | extend {i j k} : Path i j → parent c k = some j → Path i k

def earlier (x y : Deal P) :=
  x.proposal.move.effective.before y.proposal.move.effective = true ∨
    (x.proposal.move.effective = y.proposal.move.effective ∧ Path c x.proposal.id y.proposal.id)

def linear : List (Deal P) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, earlier c y x ∧ ¬ earlier c x y) ∧ linear xs

structure Trail (xs : List (Deal P)) : Prop where
  sequence : linear c xs
  single : once xs
  known : ∀ x ∈ xs, registered c s x
  past : ∀ x ∈ xs, ∀ k, parent c x.proposal.id = some k → ∃ y ∈ xs, y.proposal.id = k

theorem ancestor {xs : List (Deal P)} (h : Trail c s xs) {i j : String} (path : Path c i j) :
    ∀ x ∈ xs, x.proposal.id = j → ∃ y ∈ xs, y.proposal.id = i := by
  induction path with
  | edge e =>
    intro x m eq
    exact h.past x m _ (by rw [eq]; exact e)
  | extend _ e ih =>
    intro x m eq
    obtain ⟨y,n,f⟩ := h.past x m _ (by rw [eq]; exact e)
    exact ih y n f

structure Front (a : Acc P) : Prop where
  trail : Trail c s a.snd
  current : a.fst ∈ a.snd
  head : ∃ tail, a.snd = a.fst :: tail
  unused : ∀ x ∈ a.snd, parent c x.proposal.id ≠ some a.fst.proposal.id
  latest : MoveDates.seen a.fst.proposal.move.effective a.snd

theorem push (xs : List (Deal P)) (p : Deal P) (prior : Trail c s xs) (reg : registered c s p)
    (fresh : p ∉ xs) (past : ∀ k, parent c p.proposal.id = some k → ∃ y ∈ xs, y.proposal.id = k)
    (before : ∀ x ∈ xs, earlier c x p) : Front c s ⟨p,p :: xs⟩ := by
  have full : ∀ x ∈ p :: xs, ∀ k, parent c x.proposal.id = some k → ∃ y ∈ xs, y.proposal.id = k := by
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact past
    exact prior.past x m
  have latest : MoveDates.seen p.proposal.move.effective xs := by
    intro x m
    rcases before x m with lt | ⟨lt,_⟩ <;> simp [Moment.before,lt] at lt ⊢ <;> omega
  have line : linear c (p :: xs) := by
    refine ⟨?_,prior.sequence⟩
    intro x m
    refine ⟨before x m,?_⟩
    rintro (lt | ⟨_,path⟩)
    · rw [latest x m] at lt; contradiction
    obtain ⟨y,n,e⟩ := ancestor c s prior path x m rfl
    exact fresh (unique c s (prior.known y n) reg e ▸ n)
  refine ⟨⟨line,⟨fresh,prior.single⟩,?_,?_⟩,.head _,⟨xs,rfl⟩,?_,MoveDates.cons _ _ _ ?_ latest⟩
  · intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact reg
    exact prior.known x m
  · intro x m k eq
    obtain ⟨y,h,e⟩ := full x m k eq
    exact ⟨y,.tail _ h,e⟩
  · intro x m eq
    obtain ⟨y,h,e⟩ := full x m _ eq
    exact fresh (unique c s (prior.known y h) reg e ▸ h)
  simp [Moment.before]

theorem descend (valid : Valid c s) (a : Acc P) (h : Front c s a) (x : Deal P) (key : String)
    (linked : s.fst.filter (·.1 == a.fst.proposal.id) = [(key,x)])
    (eq : x.proposal.move.effective = a.fst.proposal.move.effective) :
    Front c s ⟨x,x :: a.snd⟩ := by
  have m : (key,x) ∈ s.fst.filter (·.1 == a.fst.proposal.id) := by rw [linked]; exact .head _
  obtain ⟨mem,id⟩ := List.mem_filter.mp m
  have same : key = a.fst.proposal.id := by simpa using id
  obtain ⟨reg,par⟩ := valid.1 _ mem
  subst key
  refine push c s a.snd x h.trail reg (fun m => h.unused x m par) ?_ ?_
  · intro k e
    exact ⟨a.fst,h.current,Option.some.inj (par.symm.trans e)⟩
  intro y n
  obtain ⟨tail,head⟩ := h.head
  have line := h.trail.sequence
  rw [head] at n line
  rcases List.mem_cons.mp n with rfl | n
  · exact Or.inr ⟨eq.symm,.edge par⟩
  rcases (line.1 y n).1 with lt | ⟨time,path⟩
  · exact Or.inl (by rw [eq]; exact lt)
  exact Or.inr ⟨time.trans eq.symm,.extend path par⟩

theorem block (valid : Valid c s) (fuel i : Nat) (a b : Acc P) (h : Front c s a)
    (ok : Std.Range.forIn.loop (child s.fst) fuel i s.fst.length 1 a = .ok b) :
    Front c s b ∧ b.fst.proposal.move.effective = a.fst.proposal.move.effective := by
  induction fuel generalizing i a with
  | zero =>
    rw [Std.Range.forIn.loop] at ok
    split at ok <;> cases ok <;> exact ⟨h,rfl⟩
  | succ n ih =>
    rw [Std.Range.forIn.loop] at ok
    split at ok
    · cases ok; exact ⟨h,rfl⟩
    obtain ⟨step,e,u⟩ := (bind_ok ..).mp ok
    simp only [child,pure,Except.pure] at e
    repeat' first | split at e | contradiction
    · cases e; cases u; exact ⟨h,rfl⟩
    · rename_i _ key x linked date _
      cases e
      have eq : x.proposal.move.effective = a.fst.proposal.move.effective := by simpa using date
      obtain ⟨next,last⟩ := ih (i+1) _ (descend c s valid a h x key linked eq) u
      exact ⟨next,last.trans eq⟩

def ordered : List (Deal P) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.proposal.move.effective.before y.proposal.move.effective = true) ∧ ordered xs

theorem roots (valid : Valid c s) (ps xs out : List (Deal P)) (h : Trail c s xs)
    (start : ps ≠ []) (sorted : ordered ps)
    (known : ∀ p ∈ ps, registered c s p ∧ parent c p.proposal.id = none)
    (earlier : ∀ p ∈ ps, ∀ x ∈ xs, x.proposal.move.effective.before p.proposal.move.effective = true)
    (ok : List.forIn.loop (root s.fst) ps xs = .ok out) :
    ∃ a : Acc P, out = a.snd ∧ Front c s a := by
  induction ps generalizing xs with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.forIn.loop] at ok
    obtain ⟨_,e,u⟩ := (bind_ok ..).mp ok
    unfold root at e
    obtain ⟨a,step,eq⟩ := (bind_ok ..).mp e
    cases eq
    obtain ⟨reg,par⟩ := known p (.head _)
    have fresh : p ∉ xs := fun m => by have bad := earlier p (.head _) p m; simp [Moment.before] at bad
    have cur := push c s xs p h reg fresh (by simp [par]) (by
      intro x m
      exact .inl (earlier p (.head _) x m))
    obtain ⟨front,time⟩ := block c s valid s.fst.length 0 _ a cur step
    by_cases empty : ps = []
    · subst ps; cases u; exact ⟨a,rfl,front⟩
    refine ih _ front.trail empty sorted.2 (fun q m => known q (.tail _ m)) ?_ u
    intro q m x n
    have le := front.latest x n
    have lt := sorted.1 q m
    change a.fst.proposal.move.effective = p.proposal.move.effective at time
    rw [time] at le
    simp [Moment.before] at le lt ⊢
    omega

end Obligations.Audit.MoveTrail
