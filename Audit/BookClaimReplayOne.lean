import Audit.BookClaimReplay
namespace Obligations.Audit.BookClaimReplayOne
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

def archive (a : Release String) (o : Receipt) : Receipt :=
  {o with book := {o.book with releases := [.single a]}}

theorem once (a : Release String) (b : Ledger) (cut known : Moment)
    (fresh : b.releases = []) (free : b.pacts = [])
    (whenOk : known.before cut = false) :
    a.apply b cut known = (record a b cut known).map (archive a) := by
  rcases b with ⟨duties,records,proofs,pacts,docs⟩
  change docs = [] at fresh
  change pacts = [] at free
  subst docs pacts
  let b : Ledger := ⟨duties,records,proofs,[],[]⟩
  have one : [Document.single a].eraseDups = [Document.single a] := rfl
  unfold Release.apply
  unfoldRelease Document.apply
  simp only [whenOk,Bool.false_eq_true,if_false,one,List.map_nil,List.filter_nil,List.any_nil,
    List.mapM_cons,List.mapM_nil,bind,Except.bind,pure,Except.pure]
  have date : orderDate (.single a) b cut known =
      (evaluate a b cut known).map (fun x => x.2.getD cut) := by
    unfold orderDate
    unfoldRelease Document.orderDate
    cases h : evaluate a b cut known <;> unfold evaluate at h <;> dsimp only <;> erw [h] <;> rfl
  unfold orderDate at date
  erw [date]
  cases e : evaluate a b cut known with
  | error err =>
    have fail : record a b cut known = .error err := by
      unfold record
      unfoldRelease Release.post
      unfold evaluate at e
      erw [e]
      rfl
    erw [fail]
    rfl
  | ok x =>
    simp only [Except.map,List.foldr,Delay.orderedInsert,List.forIn_cons,List.forIn_nil,
      bind,Except.bind,pure,Except.pure,beq_self_eq_true,if_true]
    have same : single (.single a) b cut known = record a b cut known := rfl
    unfold single at same
    erw [same]
    cases record a b cut known <;> rfl

def keep (ds : List Doc) (p : Pact) :=
  !(p.fromRelease && (ds.map Document.id).contains p.id)

def reset (b : Ledger) : Ledger :=
  {b with pacts := b.pacts.filter (keep b.releases)}

theorem clean (b : Ledger) (a : Release String) (cut known : Moment) :
    a.apply b cut known = a.apply (reset b) cut known := by
  have twice : (b.pacts.filter (keep b.releases)).filter (keep b.releases) =
      b.pacts.filter (keep b.releases) := by
    generalize b.pacts = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases e : keep b.releases x <;> simp [List.filter,e,ih]
  unfold Release.apply
  unfoldRelease Document.apply
  unfold reset keep at *
  dsimp only
  rw [twice]

theorem restored (b : Ledger) (a : Release String) (cut known : Moment) (o : Receipt)
    (fresh : b.releases = []) (free : b.pacts = [])
    (run : a.apply b cut known = .ok o) :
    reset o.book = {b.throughDate cut with releases := [.single a]} := by
  have time : known.before cut = false := by
    cases h : known.before cut with
    | false => rfl
    | true =>
      unfold Release.apply at run
      revert run
      unfoldRelease Document.apply
      simp only [h,if_true]
      intro fail
      contradiction
  rw [once a b cut known fresh free time] at run
  cases e : record a b cut known with
  | error err => rw [e] at run; contradiction
  | ok r =>
    rw [e] at run
    have eq : archive a r = o := Except.ok.inj run
    subst o
    rcases posted a b cut known r e with h | ⟨p,h,id,eq⟩
    · simp only [archive,reset,h]
      have no : (b.throughDate cut).pacts = [] := free
      rw [no]
      rfl
    · simp only [archive,reset,eq,free]
      have no : (b.throughDate cut).pacts = [] := free
      rw [no]
      have discard : keep [.single a] p = false := by
        change (!(p.fromRelease && [a.id].contains p.id)) = false
        simp [h,id]
      simp [List.filter,discard]

end Obligations.Audit.BookClaimReplayOne
