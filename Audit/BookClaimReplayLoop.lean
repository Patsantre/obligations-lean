import Audit.BookClaimReplayDates
namespace Obligations.Audit.BookClaimReplayLoop
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Forgiveness (Document)
open Surety (Moment)
open BookClaimReplay
open BookClaimReplayOne BookClaimReplayQueue
open BookClaimReplayDates

def strip (ds : List Doc) (b : Ledger) : Ledger := {b with pacts := b.pacts.filter (keep ds)}

def valid (ds : List Doc) (start : Ledger) (cut : Moment) (b : Ledger) :=
  strip ds b = start ∧ b.throughDate cut = b

theorem cleared (ds : List Doc) (a : Release String) (p : Pact)
    (mem : Document.single a ∈ ds) (tag : p.fromRelease = true) (id : p.id = a.id) :
    keep ds p = false := by
  have found : a.id ∈ ds.map Document.id :=
    List.mem_map.mpr ⟨.single a,mem,rfl⟩
  have membership (x : String) (xs : List String) : xs.contains x = true ↔ x ∈ xs := by
    induction xs with
    | nil => simp [List.contains]
    | cons a xs ih => simp [List.contains,List.elem] at *; cases e : x == a <;> simp_all
  simp [keep,tag,id,(membership _ _).mpr found]

theorem advance (ds : List Doc) (start : Ledger) (cut known : Moment) (b : Ledger)
    (a : Release String) (r : Receipt)
    (good : valid ds start cut b) (mem : Document.single a ∈ ds)
    (done : record a b cut known = .ok r) :
    valid ds start cut r.book := by
  obtain ⟨keepEq,slice⟩ := good
  rcases posted a b cut known r done with no | ⟨p,tag,id,eq⟩
  · rw [no,slice];exact ⟨keepEq,slice⟩
  rw [eq,slice]
  constructor
  · simp only [strip,List.filter_cons,cleared ds a p mem tag id,Bool.false_eq_true,if_false]
    exact keepEq
  · exact congrArg (fun l : Ledger => {l with pacts := p :: b.pacts}) slice

theorem transition (ds : List Doc) (start : Ledger) (cut known : Moment)
    (doc : Doc) (x : Dated) (s : State) (out : ForInStep State)
    (good : valid ds start cut s.1)
    (has : ∃ a : Release String, x.2 = .single a ∧ Document.single a ∈ ds)
    (done : step doc cut known x s = .ok out) :
    ∃ next, out = .yield next ∧ valid ds start cut next.1 := by
  obtain ⟨a,eq,mem⟩ := has
  unfold step at done
  obtain ⟨r,posted,done⟩ := peel done
  rw [eq] at posted
  have ok := advance ds start cut known s.1 a r good mem posted
  split at done <;> exact ⟨_,(Except.ok.inj done).symm,ok⟩

theorem loop (ds : List Doc) (start : Ledger) (cut known : Moment)
    (doc : Doc) (xs : List Dated) (s last : State)
    (good : valid ds start cut s.1)
    (has : ∀ x ∈ xs, ∃ a : Release String, x.2 = .single a ∧ Document.single a ∈ ds)
    (done : forIn xs s (step doc cut known) = .ok last) :
    valid ds start cut last.1 := by
  induction xs generalizing s with
  | nil =>
    have eq : s = last := Except.ok.inj done
    exact eq ▸ good
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨out,ht,h⟩ := peel done
    obtain ⟨next,rfl,v⟩ := transition ds start cut known doc x s out good (has x (by simp)) ht
    exact ih next v (fun y hy => has y (by simp [hy])) h

end Obligations.Audit.BookClaimReplayLoop
