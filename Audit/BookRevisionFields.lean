import Audit.BookRevisionReplay
namespace Obligations.Audit.BookRevision
open IndependentGuarantee IndependentGuarantee.Variation
variable {K P A : Type}

def edit (write : Change K → Option A) (c : Change K) (x : A) : Option A :=
  match c with
  | .revoke => none
  | c => some ((write c).getD x)

structure Field (K P A : Type) where
  read : Terms K P → A
  write : Change K → Option A
  holder : ∀ g p, read {g with beneficiary := p} = read g
  step : ∀ c g, (update c g).map read = edit write c (read g)

def amount : Field K P (Quantity K) :=
  ⟨Terms.quantity,fun | .amount v => some v | _ => none,
    fun _ _ => rfl, by intro c g; cases c <;> rfl⟩

def offset : Field K P (AssignedSetoff K) :=
  ⟨Terms.assignedSetoff,fun | .setoff v => some v | _ => none,
    fun _ _ => rfl, by intro c g; cases c <;> rfl⟩

def transfer : Field K P AssignmentClause :=
  ⟨Terms.assignment,fun | .assignment v => some v | _ => none,
    fun _ _ => rfl, by intro c g; cases c <;> rfl⟩

theorem external_field (f : Field K P A) (s : State K P) (t : Moment) :
    (s.external t).map f.read =
      replay (edit f.write) (fun r => byTime r.atTime t) s.revisions (some (f.read s.initial)) := by
  refine Eq.trans ?_ (projection f.read _ f.step _ _ (some s.initial))
  let v := replay update (fun r : Effective K => byTime r.atTime t) s.revisions (some s.initial)
  change (v.map (fun g => {g with beneficiary := s.holderAt t})).map f.read = v.map f.read
  cases v <;> simp [f.holder]

theorem internal_field [DecidableEq K] (f : Field K P A) (s : State K P) (t known : Moment) :
    (s.internal t known).map f.read =
      replay (edit f.write) (inside s t known) s.revisions (some (f.read s.initial)) := by
  rw [internal_eq]
  exact projection f.read _ f.step _ _ _

end Obligations.Audit.BookRevision
