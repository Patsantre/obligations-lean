import Audit.TransferRunAmounts

namespace Obligations.Audit.TransferRun
open ClaimTransfer Priority TransferPriority TransferDelta TransferReplay
open TransferArchive (material record add)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

theorem opening (k : Case P) (stop seen : Moment) (b : Book P)
    (ok : archive k stop seen = .ok b) :
    ∃ p, (record k seen).balance = .ok (some p) ∧ balance p = b.start ∧
      p.holder = some b.title.recipient ∧ p.assigned + p.discharged =
        k.contest.bundle.link.origin.principal := by
  obtain ⟨_,_,_,_,_,_,start,_⟩ := (run_iff ..).mp ok
  obtain ⟨_,p,_,_,get,⟨matchesP,amount,_⟩,eq⟩ := start
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,holder,_⟩ := matchesP
  exact ⟨p,get,eq,holder,amount⟩

theorem sameStart (k : Case P) (stop seen : Moment) (b : Book P)
    (o : TransferCommon.Outcome P) (ok : archive k stop seen = .ok b)
    (got : (record k seen).combined = .ok o) :
    b.start.due = o.split.share ∧ b.start.discharged = o.split.discharged ∧
    b.title.recipient = o.split.holder ∧
    b.last.due + total Line.applied b.lines = o.split.share ∧
    o.split.discharged + total Line.applied b.lines = b.last.discharged ∧
    b.last.due + b.last.discharged = k.contest.bundle.link.origin.principal := by
  obtain ⟨p,e,eq,holder,_⟩ := opening k stop seen b ok
  obtain ⟨⟨q,f,h,_,share,_,used,_⟩,_⟩ := TransferArchive.details k seen o got
  have same := Option.some.inj (Except.ok.inj (e.symm.trans f))
  subst q
  obtain ⟨_,_,_,_,_,_,_,pathOk,_,z,_,_,_,⟨_,sum,_⟩,last⟩ := (run_iff ..).mp ok
  obtain ⟨_,_,d,u,_⟩ := accounts _ _ _ _ _ _ _ pathOk
  have a : b.start.due = o.split.share := (congrArg Balance.due eq).symm.trans share
  have m : b.start.discharged = o.split.discharged := (congrArg Balance.discharged eq).symm.trans used
  rw [m] at u
  exact ⟨a,m,Option.some.inj (holder.symm.trans h),d.trans a,u,by rw [← last]; exact sum⟩

theorem atEveryRow (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (ws : List (Wire P)) (ls : List (Line P))
    (ok : path c seen g prev a ws ls) (l : Line P) (m : l ∈ ls) :
    observed c seen g l.wire.time l.after ∧ l.after.due ≤ a.due ∧
      l.after.due + l.after.discharged = c.bundle.link.origin.principal := by
  induction ws generalizing prev a ls with
  | nil => cases ls <;> contradiction
  | cons w ws ih =>
    cases ls with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨_,wire,obs,_,d,_⟩,tail⟩ := ok
      rcases List.mem_cons.mp m with rfl|e
      · rw [wire]
        refine ⟨obs,by omega,?_⟩
        obtain ⟨_,p,_,_,_,⟨_,total,_⟩,eq⟩ := obs
        rw [← eq]
        exact total
      obtain ⟨v,le,tot⟩ := ih _ _ _ tail e
      exact ⟨v,by omega,tot⟩

theorem initialSegment (c : Contest P) (seen : Moment) (g : Title P)
    (prev : Moment) (a : Balance) (front back : List (Wire P)) (ls : List (Line P))
    (ok : path c seen g prev a (front ++ back) ls) :
    ∃ head tail, ls = head ++ tail ∧ path c seen g prev a front head := by
  induction front generalizing prev a ls with
  | nil => exact ⟨[],ls,rfl,trivial⟩
  | cons w ws ih =>
    cases ls with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨v,rest⟩ := ok
      obtain ⟨head,tail,rfl,h⟩ := ih _ _ _ rest
      exact ⟨x::head,tail,rfl,v,h⟩

theorem extend (c : Contest P) (w : Wire P) (seen t u : Moment) (x y : Book P)
    (left : follows c w t seen x) (right : follows c w u seen y)
    (extension : ∀ a b, raw c t = .ok a → raw c u = .ok b → ∃ tail, b = a ++ tail) :
    x.title = y.title ∧ x.start = y.start ∧ ∃ more, y.lines = x.lines ++ more := by
  obtain ⟨_,_,_,a,ha,_,sa,pa,_⟩ := left
  obtain ⟨_,_,_,b,hb,_,sb,pb,_⟩ := right
  obtain ⟨tail,rfl⟩ := extension a b ha hb
  have first := Except.ok.inj (sa.choose_spec.choose_spec.1.symm.trans sb.choose_spec.choose_spec.1)
  have title : x.title = y.title := Option.some.inj (congrArg Order.first first)
  rw [← title] at sb pb
  have start := Option.some.inj (((point_iff ..).mpr sa).symm.trans ((point_iff ..).mpr sb))
  rw [← start] at pb
  have pieces : suffix w (a ++ tail) = suffix w a ++ suffix w tail := by
    unfold suffix
    generalize a = az
    induction az with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.cons_append,List.filter]
      split
      · exact congrArg (List.cons z) ih
      exact ih
  rw [pieces] at pb
  obtain ⟨head,more,eq,ok⟩ := initialSegment _ _ _ _ _ _ _ _ pb
  have unique := Except.ok.inj (((walk_iff ..).mpr pa).symm.trans ((walk_iff ..).mpr ok))
  exact ⟨title,start,more,by rw [eq,unique]⟩

end Obligations.Audit.TransferRun
