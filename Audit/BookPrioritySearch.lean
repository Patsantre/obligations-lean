import Audit.BookTextTests
namespace Obligations.Audit.BookPriority

/- Сарбаш, гл. 1 § 2, с. 20–23. Порядок проверок для одного вопроса.
Неопределённость данных — отдельный случай нашей реконструкции. -/
inductive Origin where
  | supply | namedContract | tort | enrichment | corporate | restitution
  deriving DecidableEq

inductive Level where
  | supply | sale | named | contract | obligations | transactions | similar | principles
  | tort | enrichment | corporate | restitution
  deriving DecidableEq

def route : Origin → List Level
  | .supply => [.supply,.sale,.contract,.obligations,.transactions,.similar,.principles]
  | .namedContract => [.named,.contract,.obligations]
  | .tort => [.tort,.obligations]
  | .enrichment => [.enrichment,.obligations]
  | .corporate => [.corporate,.obligations]
  | .restitution => [.restitution,.obligations]

inductive Status where
  | absent | applicable | excluded | unknown
  deriving DecidableEq

inductive Result where
  | chosen (atLevel : Level) | excluded (atLevel : Level) | unknown (atLevel : Level) | exhausted
  deriving DecidableEq

def search (check : Level → Status) : List Level → Result
  | [] => .exhausted
  | x :: xs => match check x with
    | .absent => search check xs
    | .applicable => .chosen x
    | .excluded => .excluded x
    | .unknown => .unknown x

variable (check : Level → Status) (xs : List Level)

theorem skip (ys : List Level) (none : ∀ i ∈ xs, check i = .absent) :
    search check (xs ++ ys) = search check ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,search,none a (by simp)]
    exact ih (fun i h => none i (by simp [h]))

theorem chosen_exact (i : Level) : search check xs = .chosen i ↔
    check i = .applicable ∧ ∃ before after, xs = before ++ i :: after ∧
      ∀ j ∈ before, check j = .absent := by
  constructor
  · induction xs with
    | nil => simp [search]
    | cons a xs ih =>
      intro e
      cases ha : check a <;> simp [search,ha] at e
      · obtain ⟨hit,b,c,rfl,early⟩ := ih e
        refine ⟨hit,a::b,c,rfl,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · exact ha
        · exact early j h
      · subst a
        exact ⟨ha,[],xs,rfl,by simp⟩
  rintro ⟨hit,b,c,rfl,early⟩
  rw [skip check b _ early]
  simp [search,hit]

theorem exhausted_exact : search check xs = .exhausted ↔ ∀ i ∈ xs, check i = .absent := by
  induction xs with
  | nil => simp [search]
  | cons a xs ih => cases h : check a <;> simp [search,h,ih]

theorem unique (i j : Level) (a : search check xs = .chosen i)
    (b : search check xs = .chosen j) : i = j := Result.chosen.inj (a.symm.trans b)

theorem stop_unknown (i : Level) (ys : List Level) (early : ∀ j ∈ xs, check j = .absent)
    (miss : check i = .unknown) : search check (xs ++ i :: ys) = .unknown i := by
  rw [skip check xs _ early]
  simp [search,miss]

end Obligations.Audit.BookPriority
