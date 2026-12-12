import Audit.ThirdPartyFormer
import Audit.PublicActRegister

namespace Obligations.Audit.NoticeCoherence
open ClaimTransfer
open Surety (Moment)
open PublicActRegister (erase_members)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

private def sound (r : NoticeResult) : Prop :=
  r.state = .effective ∨ r.state = .absent ∨
  (r.state = .oldAgain ∧ r.elapsed = true) ∨ (r.state = .waitingForProof ∧ r.elapsed = false)


private def combine (a b : NoticeResult) : NoticeResult :=
  let either := fun state => a.state == state || b.state == state
  let state := if either .effective then .effective else if either .oldAgain then .oldAgain
               else if either .waitingForProof then .waitingForProof else .absent
  ⟨state,a.elapsed || b.elapsed⟩

private def precise (r : NoticeResult) := sound r ∧ (r.state = .absent → r.elapsed = false)

private theorem combined (a b : NoticeResult) (ha : precise a) (hb : precise b) :
    precise (combine a b) := by
  rcases a with ⟨s,e⟩
  rcases b with ⟨t,f⟩
  cases s <;> cases t <;> simp_all [precise,sound,combine]

def elapsed (n : Notice K P) (t : Moment) := n.mayPayOldAgain.any (fun x => !t.before x)

private theorem letter (n : Notice K P) (p : Proposal K P) (t : Moment) (x : NoticeState)
    (read : n.state p t = .ok x) (sure : x ≠ .uncertain) :
    precise ⟨x,x != .absent && elapsed n t⟩ := by
  unfold Notice.state at read
  simp only [bind,Except.bind,pure,Except.pure] at read
  split at read
  · cases read; exact ⟨.inr (.inl rfl),fun _ => rfl⟩
  split at read <;> repeat' first | split at read | contradiction
  all_goals cases read <;> simp_all [precise,sound,elapsed] <;> assumption

private def valid (xs : List NoticeResult) := xs ≠ [] ∧ ∀ x ∈ xs, precise x

private theorem dedup (xs : List NoticeResult) (h : valid xs) : valid xs.eraseDups := by
  refine ⟨?_,fun x hx => h.2 x ((erase_members ..).mp hx)⟩
  intro e
  cases xs with
  | nil => exact h.1 rfl
  | cons x xs =>
    have mem := (erase_members x (x::xs)).mpr (.head _)
    rw [e] at mem
    cases mem

private theorem refresh (xs : List NoticeResult) (v : valid xs) (z : NoticeResult)
    (ok : precise z) (uncertain : Prop) [Decidable uncertain] :
    valid (if uncertain then xs ++ xs.map (fun x => combine x z)
      else xs.map (fun x => combine x z)).eraseDups := by
  apply dedup
  have mapped : valid (xs.map (fun x => combine x z)) := by
    refine ⟨by cases xs with | nil => exact False.elim (v.1 rfl) | cons _ _ => simp,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact combined y z (v.2 y hy) ok
  split
  · refine ⟨by simp [v.1],?_⟩
    intro x hx
    exact ((ChoiceLossBook.mem_append ..).mp hx).elim (v.2 x) (mapped.2 x)
  exact mapped

def step (p : Proposal K P) (t : Moment) (n : Notice K P) (xs : List NoticeResult) :
    Except Issue (ForInStep (List NoticeResult)) := do
  let actual ← n.state p t
  if actual = .absent then return .yield xs
  let y ← if actual = .uncertain then ({n with delivery := .received t} : Notice K P).state p t
          else pure actual
  let delivered := xs.map fun x => combine x ⟨y,y != .absent && elapsed n t⟩
  return .yield (if actual = .uncertain then xs ++ delivered else delivered).eraseDups

private theorem step_ok (p : Proposal K P) (t : Moment) (n : Notice K P) (xs : List NoticeResult)
    (v : valid xs) (out) (ok : step p t n xs = .ok out) :
    ∃ ys, out = .yield ys ∧ valid ys := by
  unfold step at ok
  cases e : n.state p t with
  | error _ => simp [e,bind,Except.bind] at ok
  | ok x =>
    simp only [e,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · exact ⟨xs,(Except.ok.inj ok).symm,v⟩
    by_cases h : x = .uncertain
    · let _copy : Notice K P := {n with delivery := .received t}
      rw [if_pos h] at ok
      cases r : _copy.state p t with
      | error _ => dsimp only [_copy] at r; simp [r,Except.bind] at ok
      | ok y =>
        have sure : y ≠ .uncertain := by
          intro eq
          subst y
          unfold Notice.state at r
          simp [_copy,pure,Except.pure,bind,Except.bind] at r
          repeat' first | split at r | cases r
        have good := letter _copy p t y r sure
        dsimp only [_copy] at r
        simp only [r,Except.bind] at ok
        exact ⟨_,(Except.ok.inj ok).symm,refresh xs v _ good (x = .uncertain)⟩
    · rw [if_neg h] at ok
      exact ⟨_,(Except.ok.inj ok).symm,refresh xs v _ (letter n p t x e h) (x = .uncertain)⟩

private theorem loop (ns : List (Notice K P)) (p : Proposal K P) (t : Moment)
    (xs ys : List NoticeResult) (v : valid xs)
    (ok : List.forIn.loop (step p t) ns xs = .ok ys) : valid ys := by
  induction ns generalizing xs with
  | nil =>
    simp [List.forIn.loop,pure,Except.pure] at ok
    exact ok ▸ v
  | cons n ns ih =>
    cases h : step p t n xs with
    | error _ => simp [List.forIn.loop,h,bind,Except.bind] at ok
    | ok z =>
      obtain ⟨mid,rfl,w⟩ := step_ok p t n xs v z h
      simp only [List.forIn.loop,h,bind,Except.bind] at ok
      exact ih mid w ok

private def proofUpdate (x : NoticeResult) :=
  if x.state = .absent then x else {x with state := .effective}

def run (ns : List (Notice K P)) (p : Proposal K P) (t : Moment)
    (ps : List (TransferProof K P)) : Except Issue (List NoticeResult) := do
  let xs ← List.forIn.loop (step p t) ns [{}]
  if ps.any (·.supports p t) then return (xs.map proofUpdate).eraseDups
  return xs

theorem eq_run (ns : List (Notice K P)) (p : Proposal K P) (t : Moment)
    (ps : List (TransferProof K P)) : noticeResults ns p t ps = run ns p t ps := by
  rfl

variable (ns : List (Notice K P)) (p : Proposal K P) (t : Moment)
    (ps : List (TransferProof K P)) (rs : List NoticeResult)

private theorem checked (read : noticeResults ns p t ps = .ok rs) :
    rs ≠ [] ∧ ∀ x ∈ rs, precise x ∧
      (ps.any (·.supports p t) = true → x.state = .absent ∨ x.state = .effective) := by
  rw [eq_run] at read
  unfold run at read
  cases h : List.forIn.loop (step p t) ns [{}] with
  | error _ => simp [h,bind,Except.bind] at read
  | ok ys =>
    have v := loop ns p t _ ys (by simp [valid,precise,sound]) h
    simp only [h,bind,Except.bind,pure,Except.pure] at read
    split at read
    · cases read
      have ne : (ys.map proofUpdate).eraseDups ≠ [] := by
        intro e
        cases ys with
        | nil => exact v.1 rfl
        | cons z zs =>
          have mem := (erase_members (proofUpdate z) ((z::zs).map proofUpdate)).mpr (.head _)
          rw [e] at mem
          cases mem
      refine ⟨ne,?_⟩
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((erase_members ..).mp hx)
      unfold proofUpdate
      split
      · exact ⟨v.2 z hz,fun _ => .inl (by assumption)⟩
      · exact ⟨by simp [precise,sound],fun _ => .inr rfl⟩
    · cases read
      exact ⟨v.1,fun x hx => ⟨v.2 x hx,fun yes => False.elim (by contradiction)⟩⟩

theorem nonempty (read : noticeResults ns p t ps = .ok rs) : rs ≠ [] :=
  (checked ns p t ps rs read).1

def link (n : NoticeResult) : LinkReport K P :=
  ⟨p.id,p.move.toParty,n.state != .absent,true,n.state = .effective || ps.any (·.supports p t),n.elapsed⟩

def advice (old : P) (n : NoticeResult) : Advice K P :=
  (Review.read {advice := {notifiedPayee := old}} (link p t ps n)).advice

def allowed (old : P) (a : Advice K P) : Bool :=
  a.notifiedPayee == old || a.mayAlsoPay == some old

theorem agrees (read : noticeResults ns p t ps = .ok rs)
    (distinct : p.move.toParty ≠ p.move.fromParty) :
    rs ≠ [] ∧ ∀ n ∈ rs, allowed p.move.fromParty (advice p t ps p.move.fromParty n) =
      ThirdPartyFormer.permitsOld n := by
  obtain ⟨ne,h⟩ := checked ns p t ps rs read
  refine ⟨ne,?_⟩
  intro n hn
  obtain ⟨⟨good,_⟩,docs⟩ := h n hn
  unfold advice link
  generalize ps.any (·.supports p t) = has at docs ⊢
  cases n with
  | mk x b =>
    cases x <;> cases b <;> cases has <;>
      simp_all [sound,allowed,List.isEmpty,ThirdPartyFormer.permitsOld,Review.read]

open Consistency in
theorem registered (old : P) (n : NoticeResult) (notified : n.state ≠ .absent) :
    Composition.Witness AssignmentNoticeConsistency.model
      ⟨⟨old,[],link p t ps n,[]⟩,t,t,()⟩ (advice p t ps old n) := by
  let a : Assessment (AssignmentNoticeConsistency.History K P) Unit :=
    ⟨⟨old,[],link p t ps n,[]⟩,t,t,()⟩
  have valid : AssignmentNoticeConsistency.model.admissible a :=
    ⟨by change (n.state != NoticeState.absent) = true; simp [notified],by simp [a]⟩
  obtain ⟨o,w⟩ := AssignmentNoticeConsistency.notice_realizable a valid
  have eq : advice p t ps old n = o := w.2 () () (.instruction _) rfl
  exact eq.symm ▸ w

def choices (old : P) :=
  let start : Review K P := {advice := {notifiedPayee := old}}
  ((rs.map (fun n => start.read (link p t ps n))).eraseDups.map Review.advice).eraseDups

theorem single (c : Series K P I) (q : Nat)
    (read : noticeResults c.base.notices p t c.base.proofs = .ok rs)
    (time : t.before p.move.effective = false) :
    c.possibleInstructions [⟨p,.passed,q,0⟩] t =
      .ok (choices p t c.base.proofs rs c.base.claim.creditor) := by
  let reports : Except Issue (List (LinkReport K P)) := do
    let xs ← noticeResults c.base.notices p t c.base.proofs
    return xs.map (link p t c.base.proofs)
  simp only [Series.possibleInstructions,List.forIn,List.forIn.loop,ForIn.forIn,time,
    Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
  have success : reports = .ok (rs.map (link p t c.base.proofs)) := by
    simp [reports,read,bind,Except.bind,pure,Except.pure]
  split <;> rename_i h <;> split at h <;> rename_i h2 <;> split at h2 <;> rename_i h3
  all_goals have eq := success.symm.trans h3
  all_goals cases eq <;> cases h2 <;> cases h
  simp [choices,List.bind,Function.comp_def]

theorem member (old : P) (a : Advice K P) :
    a ∈ choices p t ps rs old ↔ ∃ n ∈ rs, advice p t ps old n = a := by
  unfold choices
  rw [erase_members,List.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ((erase_members ..).mp h)
    exact ⟨n,hn,rfl⟩
  · rintro ⟨n,hn,rfl⟩
    exact ⟨_,(erase_members ..).mpr (List.mem_map.mpr ⟨n,hn,rfl⟩),rfl⟩

theorem consensus (c : Series K P I) (q : Nat)
    (read : noticeResults c.base.notices p t c.base.proofs = .ok rs)
    (time : t.before p.move.effective = false)
    (old : c.base.claim.creditor = p.move.fromParty)
    (distinct : p.move.toParty ≠ p.move.fromParty) :
    ∃ outcomes, c.possibleInstructions [⟨p,.passed,q,0⟩] t = .ok outcomes ∧
      (∀ b, consistentNotice (outcomes.map (allowed p.move.fromParty)) = .ok b ↔
        ∀ n ∈ rs, ThirdPartyFormer.permitsOld n = b) ∧
      (∀ a ∈ outcomes, a.notifiedPayee = p.move.fromParty ∨
        ∃ n ∈ rs, Consistency.Composition.Witness AssignmentNoticeConsistency.model
          ⟨⟨p.move.fromParty,[],link p t c.base.proofs n,[]⟩,t,t,()⟩ a) := by
  obtain ⟨ne,same⟩ := agrees _ _ _ _ _ read distinct
  have eq := single p t rs c q read time
  rw [old] at eq
  refine ⟨_,eq,?_,?_⟩
  · intro b
    rw [FormerCreditorPayment.consensus_iff]
    constructor
    · intro h n hn
      rw [← same n hn]
      exact h.2 _ (List.mem_map.mpr ⟨_,(member ..).mpr ⟨n,hn,rfl⟩,rfl⟩)
    · intro all
      constructor
      · intro empty
        obtain ⟨n,hn⟩ : ∃ n, n ∈ rs := by
          cases rs with
          | nil => exact False.elim (ne rfl)
          | cons x _ => exact ⟨x,.head _⟩
        have m := (member p t c.base.proofs rs p.move.fromParty _).mpr ⟨n,hn,rfl⟩
        have bad := (List.mem_map (f := allowed p.move.fromParty)).mpr ⟨_,m,rfl⟩
        rw [empty] at bad
        cases bad
      · intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨n,hn,rfl⟩ := (member ..).mp ha
        exact (same n hn).trans (all n hn)
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := (member ..).mp ha
    by_cases h : n.state = .absent
    · left; simp [advice,link,Review.read,h]
    exact .inr ⟨n,hn,registered p t _ _ n h⟩

end Obligations.Audit.NoticeCoherence
