import Audit.BookFindingRead
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.Variation

def visible (facts : List Finding) (t : Moment) := facts.filter fun f => byTime f.knownAt t
def finish (xs : List Finding) : Option Finding → Except Issue Finding
  | none => .error .findingUnknown
  | some last => if conflict xs last then .error .conflictingEvidence else .ok last

def step (f : Finding) (latest : Option Finding) : Except Issue (ForInStep (Option Finding)) :=
  if latest.all (fun a => a.knownAt.before f.knownAt) then do
    pure PUnit.unit
    pure (ForInStep.yield (some f))
  else do
    pure PUnit.unit
    pure (ForInStep.yield latest)

theorem fold (facts : List Finding) (t : Moment) :
    actual facts t = finish (visible facts t) ((visible facts t).foldl advance none) := by
  have h := scan_eq (visible facts t) none
  let loop := forIn (visible facts t) none step
  change (loop >>= fun r => pure r) = _ at h
  change (do
    let latest ← loop
    let some last := latest | throw Issue.findingUnknown
    if conflict (visible facts t) last then throw Issue.conflictingEvidence
    return last) = (finish (visible facts t) ((visible facts t).foldl advance none) : Except Issue Finding)
  cases e : loop with
  | error err => rw [e] at h; cases h
  | ok out =>
    rw [e] at h
    have eq : out = (visible facts t).foldl advance none := Except.ok.inj h
    rw [←eq]
    cases out with
    | none => rfl
    | some last =>
      simp only [bind,Except.bind,pure,Except.pure,finish]

end Obligations.Audit.BookFinding
