import Audit.BatchOnce
import Audit.SetoffStages

namespace Obligations.Audit.BatchStages
open Setoff Discharge BatchOnce BatchRows
open Surety (Moment)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (seen : Moment)

theorem refused (n : Notice P) (same : n.active.target = n.passive.target) :
    n.permitted seen = some false := by
  change Delay.together (some (n.declarant == n.active.target.creditor &&
    n.active.target.debtor == n.passive.target.creditor &&
    n.declarant == n.passive.target.debtor && n.recipient == n.passive.target.creditor &&
    n.declarant != n.recipient) :: _) = some false
  have bad : (n.declarant == n.active.target.creditor &&
    n.active.target.debtor == n.passive.target.creditor &&
    n.declarant == n.passive.target.debtor && n.recipient == n.passive.target.creditor &&
    n.declarant != n.recipient) = false := by
    cases h : (n.declarant == n.active.target.creditor &&
      n.active.target.debtor == n.passive.target.creditor &&
      n.declarant == n.passive.target.debtor && n.recipient == n.passive.target.creditor &&
      n.declarant != n.recipient)
    · rfl
    simp [same] at h
    obtain ⟨⟨⟨⟨a,_⟩,_⟩,b⟩,ne⟩ := h
    exact False.elim (ne (a.trans b.symm))
  simp [bad,Delay.together]

theorem empty (b : Book String P) (n : Notice P) (no : n.permitted seen = some false) :
    n.stages b seen = .ok [] := by
  unfold Notice.stages
  cases n.delivered with
  | none => rfl
  | some t =>
    simp only []
    split
    · rfl
    rename_i blocked
    apply False.elim
    apply blocked
    change (seen.before t || n.limit == some 0 || n.permitted seen == some false) = true
    simp [no]

theorem stages (n : Notice P) (b : Book String P) (xs : List (Stage P))
    (ok : n.stages b seen = .ok xs) : ∀ s ∈ xs, Valid s ∧ s.notice.permitted seen ≠ some false := by
  intro s mem
  obtain ⟨eq,_,_,t,_,time⟩ := SetoffStages.stages n seen b _ xs ok s mem
  have no : n.permitted seen ≠ some false := by
    intro denied
    rw [empty seen b n denied] at ok
    cases ok
    contradiction
  refine ⟨⟨?_,?_⟩,by rw [eq]; exact no⟩
  · rw [eq]
    exact fun same => no (refused seen n same)
  · rw [time]
    split <;> simp [Moment.before] at * <;> omega

def Good (xs : List (Stage P)) := ∀ s ∈ xs, Valid s

def Allowed (xs : List (Stage P)) := ∀ s ∈ xs, Valid s ∧ s.notice.permitted seen ≠ some false

private theorem gather (b : Book String P) (tail : List (Notice P))
    (acc xs : List (Stage P)) (start : Allowed seen acc)
    (run : List.forIn.loop (m := Except (Issue String)) (fun a out => do
      pure (.yield ((← a.stages b seen) ++ out))) tail acc = .ok xs) :
    Allowed seen xs := by
  induction tail generalizing acc with
  | nil => cases run; exact start
  | cons a rest ih =>
    rw [List.forIn.loop] at run
    cases h : a.stages b seen with
    | error e => simp [h,bind,Except.bind] at run
    | ok ys =>
      simp only [h,bind,Except.bind,pure,Except.pure] at run
      apply ih (ys ++ acc) _ run
      intro s m
      have split (zs : List (Stage P)) : s ∈ zs ++ acc → s ∈ zs ∨ s ∈ acc := by
        induction zs with
        | nil => simp
        | cons z zs sub =>
          intro u
          rcases List.mem_cons.mp u with rfl | v
          · exact .inl (.head _)
          exact (sub v).imp_left (List.Mem.tail _)
      rcases split ys m with first | last
      · exact stages seen a b ys h s first
      exact start _ last

theorem allowed (b : Book String P) (ns : List (Notice P)) (xs : List (Stage P))
    (run : noticeStages b ns seen = .ok xs) : Allowed seen (byDecision xs) := by
  intro s mem
  have m := SetoffStages.source xs s mem
  simp only [noticeStages,collectStages] at run
  split at run
  · contradiction
  split at run
  · cases run; contradiction
  simp only [pure,Except.pure,bind,Except.bind] at run
  split at run
  · contradiction
  rename_i ys result
  cases run
  exact gather seen (sourceBook b (ns.eraseDups.map (·.id))) ns.eraseDups [] xs
    (by simp [Allowed]) result s m

theorem ordered (b : Book String P) (ns : List (Notice P)) (xs : List (Stage P))
    (run : noticeStages b ns seen = .ok xs) : Good (byDecision xs) :=
  fun s m => (allowed seen b ns xs run s m).1

/-- Во всём перечне заявлений единица одного требования может войти
максимум в одну новую запись, независимо от стороны зачёта и даты решения. -/
theorem once (b : Book String P) (ns : List (Notice P)) (l : Result P)
    (run : evaluate b ns seen = .ok l) (k : Target String P) (u : Nat) :
    uses k u l.book.records ≤ uses k u (sourceBook b (ns.eraseDups.map (·.id))).records + 1 := by
  obtain ⟨xs,plan,sorted,_,steps⟩ := evaluate_replays b ns seen l run
  exact replay k u seen _ b ns l sorted (ordered seen b ns xs plan) steps

end Obligations.Audit.BatchStages
