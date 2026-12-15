import Audit.BookClaimMutualPair
namespace Obligations.Audit.BookClaimMutualLoop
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
open BookClaimReplayLoop (valid strip)
open BookClaimReplayArchive (initial retain noPacts)
open BookClaimMutual
open BookClaimMutualPair

theorem cleared (ds : List Doc) (a : Doc) (p : Pact)
    (mem : a ∈ ds) (tag : p.fromRelease = true) (id : p.id = a.id) :
    keep ds p = false := by
  have found : a.id ∈ ds.map Document.id :=
    List.mem_map.mpr ⟨a,mem,rfl⟩
  have membership (x : String) (xs : List String) : xs.contains x = true ↔ x ∈ xs := by
    induction xs with
    | nil => simp [List.contains]
    | cons a xs ih => simp [List.contains,List.elem] at *; cases e : x == a <;> simp_all
  simp [keep,tag,id,(membership _ _).mpr found]

theorem advance (ds : List Doc) (start : Ledger) (cut known : Moment) (b : Ledger)
    (a : Doc) (r : Receipt)
    (good : valid ds start cut b) (mem : a ∈ ds)
    (done : single a b cut known = .ok r) :
    valid ds start cut r.book := by
  obtain ⟨keepEq,slice⟩ := good
  rcases postedDoc a b cut known r done with no | ⟨p,tag,id,eq⟩
  · rw [no,slice];exact ⟨keepEq,slice⟩
  rw [eq,slice]
  constructor
  · simp only [strip,List.filter_cons,cleared ds a p mem tag id,Bool.false_eq_true,if_false]
    exact keepEq
  · exact congrArg (fun l : Ledger => {l with pacts := p :: b.pacts}) slice

theorem transition (ds : List Doc) (start : Ledger) (cut known : Moment)
    (doc : Doc) (x : Dated) (s : State) (out : ForInStep State)
    (good : valid ds start cut s.1)
    (has : x.2 ∈ ds)
    (done : step doc cut known x s = .ok out) :
    ∃ next, out = .yield next ∧ valid ds start cut next.1 := by
  unfold step at done
  obtain ⟨r,posted,done⟩ := peel done
  have ok := advance ds start cut known s.1 x.2 r good has posted
  split at done <;> exact ⟨_,(Except.ok.inj done).symm,ok⟩

theorem loop (ds : List Doc) (start : Ledger) (cut known : Moment)
    (doc : Doc) (xs : List Dated) (s last : State)
    (good : valid ds start cut s.1)
    (has : ∀ x ∈ xs, x.2 ∈ ds)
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

theorem recover (doc : Doc) (ds : List Doc) (b : Ledger) (cut known : Moment) (o : Receipt)
    (start : initial b cut)
    (success : run doc ds b cut known = .ok o) :
    o.book.releases = ds ∧ base o.book = b := by
  unfold run at success
  obtain ⟨xs,hx,success⟩ := peel success
  obtain ⟨last,hl,success⟩ := peel success
  have init : valid ds b cut b := by
    refine ⟨?_,start.2.2⟩
    unfold strip
    rw [retain _ _ start.1]
  have endState := loop ds b cut known doc (sort xs) ⟨b,none,.noRelease⟩ last init
    (sorted ds xs (dated ds b cut known xs hx)) hl
  have eq : Forgiveness.Result.mk last.2.2 last.2.1 {last.1 with releases := ds} = o :=
    Except.ok.inj success
  subst o
  refine ⟨rfl,?_⟩
  change ({strip ds last.1 with releases := []} : Ledger) = b
  rw [endState.1]
  exact congrArg (fun rs => {b with releases := rs}) start.2.1.symm

end Obligations.Audit.BookClaimMutualLoop
