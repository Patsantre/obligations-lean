import Audit.TransferSharesReplay

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

variable (k : Case P) (seen : Moment) (choose : Allocation) (stop : Moment) (p : Plan P)
variable (ans : Answer P)

def valid :=
  let cut := TransferMulti.cutoff k stop p
  seen.before stop = false ∧ stop.before k.row.time = false ∧
  k.row.time.before p.proposal.move.effective = true ∧
  archive k cut seen = .ok ans.prior ∧
  (∀ v ∈ TransferMulti.wires k ans.prior, TransferMulti.clear k seen v) ∧
  clean k.contest stop = true ∧
  ∃ ws, raw k.contest stop = .ok ws ∧
    ∃ a, settle k seen ans.prior.title choose (chain k cut ans.prior p) stop =
      .ok (a,ans.disputed) ∧ TransferContinuation.report ans.prior a.account = ans.result

theorem exact : assess k seen choose stop p = .ok ans ↔ valid k seen choose stop p ans := by
  constructor
  · intro h
    unfold assess at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i t
    simp at t
    split at h <;> try contradiction
    rename_i b old
    split at h <;> try contradiction
    rename_i all
    split at h <;> try contradiction
    rename_i source
    split at h <;> try contradiction
    rename_i ws rawOk
    split at h <;> try contradiction
    rename_i a xs done
    cases h
    exact ⟨t.1.1,t.1.2,t.2,old,(TransferMulti.allClear ..).mp all,
      by simpa using source,ws,rawOk,a,done,rfl⟩
  rintro ⟨t,d,l,old,all,source,ws,rawOk,a,done,eq⟩
  simp [assess,t,d,l,old,(TransferMulti.allClear ..).mpr all,source,rawOk,done,eq]

theorem conserved (ok : assess k seen choose stop p = .ok ans) :
    let r := ans.result
    r.retained + r.acquired + r.performance + r.identity =
      k.contest.bundle.link.origin.principal ∧
    r.seller = ans.prior.title.recipient ∧ r.retained + r.acquired ≤ ans.prior.last.due ∧
    ans.prior.last.identity ≤ r.identity ∧
    ans.prior.last.discharged - ans.prior.last.identity ≤ r.performance := by
  obtain ⟨_,_,_,old,_,_,_,_,a,_,eq⟩ := (exact ..).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,s,_,_,_,⟨_,bal,id⟩,e⟩ := (run_iff ..).mp old
  have total : ans.prior.last.due + ans.prior.last.discharged =
      k.contest.bundle.link.origin.principal := by rw [← e]; exact bal
  have within : ans.prior.last.identity ≤ ans.prior.last.discharged := by rw [← e]; exact id
  have cap := a.account.withinRemaining
  have paid : a.account.remaining + a.account.byPerformance + a.account.byIdentity =
      ans.prior.last.due := a.account.methodsAccounted
  simp only [← eq,TransferContinuation.report,Account.holderBalance]
  exact ⟨by omega,trivial,by omega,by omega,by omega⟩

theorem agrees (ok : assess k seen choose stop p = .ok ans) (empty : ans.disputed = []) :
    TransferMulti.evaluate k stop seen p = .ok (ans.prior,ans.result) := by
  obtain ⟨time,date,start,old,all,cleaned,ws,rawOk,a,h,eq⟩ := (exact ..).mp ok
  obtain ⟨⟨vs,rows,_,ids⟩,plain⟩ := settled _ _ _ _ _ _ _ _ h
  have bounds := TransferMulti.bounds k stop p date start k.contest.original
  refine (TransferMulti.exact ..).mpr ⟨date,start,old,all,(TransferContinuation.exact ..).mpr
    ⟨time,bounds.2.1,ans.prior,old,⟨cleaned,?_⟩,ws,rawOk,a,plain empty,eq⟩⟩
  cases hd : TransferContinuation.disputed k (TransferMulti.cutoff k stop p) stop seen
  · rfl
  unfold TransferContinuation.disputed at hd
  obtain ⟨v,m,hit⟩ := List.any_eq_true.mp hd
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true,List.any_eq_true] at hit
  obtain ⟨⟨⟨right,after⟩,limit⟩,f,mf,ref⟩ := hit
  have visible : v ∈ vs :=
    (VisiblePayments.exact _ _ _ _ _ _ rows v).mpr ⟨m,right,by simpa using limit,Or.inl after⟩
  have member : f ∈ entries k seen v := List.mem_filter.mpr ⟨mf,decide_eq_true ref⟩
  have yes : marked k seen v = true := by
    unfold marked
    cases e : entries k seen v <;> simp [e,List.isEmpty] at member ⊢
  have bad : v.id ∈ ans.disputed.map EntryResult.id := by
    rw [ids]
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨visible,yes⟩,rfl⟩
  simp [empty] at bad

end Obligations.Audit.TransferShares
