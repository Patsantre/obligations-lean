import Audit.MoveHead
import Audit.PaymentPrefix

namespace Obligations.Audit.MoveSchedule
open ClaimTransfer FileFlow MoveHead
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
abbrev Record (P : Type) := Entry String (Deal P)
abbrev Data (P : Type) := MProd (Children P) (MProd (List (Record P)) (Children P))

def collectStep (c : Series String P I) (t : Moment) (x : Deal P) (r : Data P) :
    Except Issue (ForInStep (Data P)) :=
  let p := x.proposal
  let f := c.base
  let seen := (p.id,x) :: r.snd.snd
  if p.move.right != f.claim.id || t.before p.move.effective then .ok (.yield r)
  else if p.id = f.proposal.id then .error .conflict
  else if p.move.effective.before f.proposal.move.effective then .error .chronology
  else match r.snd.snd.lookup p.id with
    | some prev => if prev != x then .error .conflict else .ok (.yield r)
    | none =>
      match (c.immediateLinks.filter (·.2 == p.id)).eraseDups with
      | [(parent,_)] => .ok (.yield ⟨(parent,x) :: r.fst,r.snd.fst,seen⟩)
      | [] =>
        if !f.proposal.move.effective.before p.move.effective then .error .chronology
        else .ok (.yield ⟨r.fst,⟨p.move.right,p.id,p.move.effective,x⟩ :: r.snd.fst,seen⟩)
      | _ => .error .ambiguousOrder

def gather (c : Series String P I) (t : Moment) (todo : List (Deal P)) (init : Data P) :=
  List.forIn.loop (collectStep c t) todo init

theorem decompose (c : Series String P I) (t : Moment) (xs)
    (late : t.before c.base.proposal.move.effective = false)
    (ok : c.movesThrough t = .ok xs) :
    ∃ data rs out, gather c t c.subsequent ⟨[],[],[]⟩ = .ok data ∧
      rowsThrough c.base.claim.id c.base.opening t data.snd.fst = .ok rs ∧
      List.forIn.loop (root data.fst) (NextTransfer.mk c.base.proposal none :: rs.map Entry.event) [] = .ok out ∧
      out.length = data.snd.snd.length + 1 ∧ xs = out.reverse := by
  simp only [Series.movesThrough,pure,Except.pure,ok_bind,err_bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  obtain ⟨⟨children,rows,seen⟩,g,h⟩ := (bind_ok ..).mp ok
  split at h
  · simp_all
  obtain ⟨rs,order,a⟩ := (bind_ok ..).mp h
  obtain ⟨out,run,e⟩ := (bind_ok ..).mp a
  split at e
  · contradiction
  rename_i lengthOk
  cases e
  refine ⟨⟨children,rows,seen⟩,rs,out,?_,order,?_,by simpa using lengthOk,rfl⟩
  · rw [← g]
    simp only [gather,ForIn.forIn,List.forIn]
    congr 1
    funext x r
    simp only [collectStep]
    cases r with
    | mk children pair =>
      cases pair with
      | mk rows seen =>
        dsimp only
        cases seen.lookup x.proposal.id with
        | some => rfl
        | none =>
          cases (c.immediateLinks.filter (·.2 == x.proposal.id)).eraseDups with
          | nil => rfl
          | cons z zs => cases z; cases zs <;> rfl
  rw [← run]
  simp only [ForIn.forIn,List.forIn,Std.Range.forIn,root,child,pure,Except.pure,throw,MonadExceptOf.throw]
  congr 1
  funext p xs
  simp only [root,Std.Range.forIn,pure,Except.pure]
  congr 2
  funext i s
  simp only [child,pure,Except.pure,throw,MonadExceptOf.throw]
  cases children.filter (fun x => x.1 == s.fst.proposal.id) with
  | nil => rfl
  | cons x tail => cases x; cases tail <;> rfl

end Obligations.Audit.MoveSchedule
