import Audit.BookClaimReleaseTerms
namespace Obligations.Audit.BookClaimReleaseRun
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
open BookClaimReleaseTerms
open Forgiveness (Document)
abbrev orderDate := releaseImpl% Document.orderDate
abbrev record := releaseImpl% Release.post
abbrev single := releaseImpl% Document.post

variable (a : Release String) (b : Ledger) (status : Status)

theorem order (h : evaluate a b (day 20) (day 20) = .ok (status,none)) :
    orderDate (.single a) b (day 20) (day 20) = .ok (day 20) := by
  unfold orderDate
  unfoldRelease Document.orderDate
  unfold evaluate at h
  dsimp only
  erw [h]
  rfl

theorem inactive (h : evaluate a b (day 20) (day 20) = .ok (status,none)) :
    single (.single a) b (day 20) (day 20) = .ok ⟨status,none,b.throughDate (day 20)⟩ := by
  change record a b (day 20) (day 20) = _
  unfold record
  unfoldRelease Release.post
  unfold evaluate at h
  dsimp only
  erw [h]
  rfl

theorem alone (fresh : b.releases = []) (free : b.pacts = [])
    (h : evaluate a b (day 20) (day 20) = .ok (status,none)) :
    a.apply b (day 20) (day 20) =
      .ok ⟨status,none,{b.throughDate (day 20) with releases := [.single a]}⟩ := by
  rcases b with ⟨duties,records,proofs,pacts,docs⟩
  change docs = [] at fresh
  change pacts = [] at free
  subst docs pacts
  let b : Ledger := ⟨duties,records,proofs,[],[]⟩
  have date := order a b status h
  have done := inactive a b status h
  have one : [Document.single a].eraseDups = [Document.single a] := rfl
  unfold Release.apply
  unfoldRelease Document.apply
  simp only [one,List.map_nil,List.filter_nil,List.any_nil,List.mapM_cons,List.mapM_nil,
    bind,Except.bind,pure,Except.pure]
  unfold orderDate at date
  unfold single at done
  erw [date]
  simp only [List.foldr,Delay.orderedInsert,List.forIn_cons,List.forIn_nil,bind,Except.bind,pure,Except.pure]
  erw [done]
  simp only [beq_self_eq_true,if_true,if_false,show (day 20).before (day 20) = false from rfl,
    Bool.false_eq_true]

theorem stopped (v : View) (o : Result) (p : possible v o) (byMain intact : Bool)
    (halt : byMain = true ∨ intact = false) :
    (offer byMain intact).apply o.2.book (day 20) (day 20) =
      .ok ⟨(expect byMain intact).1,none,
        {o.2.book.throughDate (day 20) with releases := [.single (offer byMain intact)]}⟩ := by
  obtain ⟨_,fresh,free⟩ := BookClaimRelease.allBooks v o p
  apply alone _ _ _ fresh free
  rw [decision v o p]
  cases byMain <;> cases intact <;> first | rfl | simp at halt

end Obligations.Audit.BookClaimReleaseRun
