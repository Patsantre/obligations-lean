import Audit.MomentGrid
import Audit.NoticeDiagnosis

namespace Obligations.Audit.NoticeGrid
open ClaimTransfer MomentGrid NoticeScenarios NoticeRestriction
open Surety (Moment)
variable {K P I : Type} (ts : List Moment)

inductive Similar : Notice K P → Notice K P → Prop where
  | same (n) : Similar n n
  | moved (n : Notice K P) (d : Moment) : n.sent ∈ ts →
      Similar {n with delivery := .received d} {n with delivery := .received (project ts d)}

inductive Related : List (Notice K P) → List (Notice K P) → Prop where
  | nil : Related [] []
  | cons {x y xs ys} : Similar ts x y → Related xs ys → Related (x::xs) (y::ys)

theorem reduce (t : Moment) (ns ms : List (Notice K P)) (h : Completion t ns ms)
    (endTime : t ∈ ts) (sent : ∀ n ∈ ns, n.sent ∈ ts) :
    ∃ ys, Resolves t (grid ts) ns ys ∧ Related ts ms ys ∧
      ∀ cut ∈ ts, Related ts (restrict cut ns ms) (restrict cut ns ys) := by
  induction h with
  | nil => exact ⟨[],.nil,.nil,fun _ _ => .nil⟩
  | @fixed n ns ms known _ ih =>
    obtain ⟨ys,r,s,e⟩ := ih (fun x hx => sent x (.tail _ hx))
    refine ⟨n::ys,.cons (by simp [Resolution,known]) r,.cons (.same _) s,?_⟩
    exact fun cut hc => .cons (.same _) (e cut hc)
  | @missing n ns ms unknown _ ih =>
    obtain ⟨ys,r,s,e⟩ := ih (fun x hx => sent x (.tail _ hx))
    refine ⟨{n with delivery := .notDelivered}::ys,.cons (by simp [Resolution,unknown]) r,
      .cons (.same _) s,?_⟩
    exact fun cut hc => .cons (.same _) (e cut hc)
  | @delivered n ns ms d unknown lo hi _ ih =>
    obtain ⟨ys,r,s,e⟩ := ih (fun x hx => sent x (.tail _ hx))
    have start := sent n (.head _)
    have low := (MomentGrid.compare ts d _ start).1.trans lo
    have high := (MomentGrid.compare ts d _ endTime).2.trans hi
    refine ⟨{n with delivery := .received (project ts d)}::ys,
      .cons (by rw [Resolution,if_pos unknown]; exact .inr ⟨_,member ts d,low,high,rfl⟩) r,
      .cons (.moved n d start) s,?_⟩
    intro cut hc
    rw [restrict,restrict]
    refine .cons ?_ (e cut hc)
    cases b : cut.before d <;> simp only [hide,unknown,(MomentGrid.compare ts d _ hc).2,b,
      if_true,Bool.false_eq_true,if_false]
    · exact .moved n d start
    · exact .same _

variable [DecidableEq K] [DecidableEq P]
theorem state {x y : Notice K P} (r : Similar ts x y) (p : Proposal K P) (t : Moment)
    (time : t ∈ ts) (effective : p.move.effective ∈ ts) :
    x.state p t = y.state p t := by
  cases r with
  | same => rfl
  | moved n d sent =>
    simp only [Notice.state,(MomentGrid.compare ts d _ sent).1,(MomentGrid.compare ts d _ time).2,
      (MomentGrid.compare ts d _ effective).1]

theorem step {x y : Notice K P} (r : Similar ts x y) (p : Proposal K P) (t : Moment)
    (time : t ∈ ts) (effective : p.move.effective ∈ ts) (acc : List NoticeResult) :
    NoticeCoherence.step p t x acc = NoticeCoherence.step p t y acc := by
  have eq := state ts r p t time effective
  unfold NoticeCoherence.step
  rw [eq]
  cases r <;> rfl

theorem results {xs ys : List (Notice K P)} (r : Related ts xs ys)
    (p : Proposal K P) (t : Moment) (time : t ∈ ts) (effective : p.move.effective ∈ ts)
    (ps : List (TransferProof K P)) : noticeResults xs p t ps = noticeResults ys p t ps := by
  have loop (acc : List NoticeResult) :
      List.forIn.loop (NoticeCoherence.step p t) xs acc =
      List.forIn.loop (NoticeCoherence.step p t) ys acc := by
    induction r generalizing acc with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.forIn.loop,step ts h p t time effective acc,ih]
  rw [NoticeCoherence.eq_run,NoticeCoherence.eq_run,NoticeCoherence.run,NoticeCoherence.run,loop]

theorem filter {xs ys : List (Notice K P)} (r : Related ts xs ys) (who : P) :
    Related ts (xs.filter fun n => n.sender = who) (ys.filter fun n => n.sender = who) := by
  induction r with
  | nil => exact .nil
  | @cons x y _ _ h _ ih =>
    have eq : x.sender = y.sender := by cases h <;> rfl
    by_cases same : y.sender = who
    · simp [List.filter,eq,same]; exact .cons h ih
    · simp [List.filter,eq,same]; exact ih

variable {xs ys : List (Notice K P)}

theorem reports (r : Related ts xs ys) (c : Series K P I) (t : Moment) (time : t ∈ ts) (s : Stage K P) (effective : s.proposal.move.effective ∈ ts) :
    NoticePaths.reports (replaceLetters c xs) t s = NoticePaths.reports (replaceLetters c ys) t s := by
  simp only [NoticePaths.reports,replaceLetters]
  cases s.finding.passes <;>
    simp only [if_true,Bool.false_eq_true,if_false,results ts r s.proposal t time effective,
      results ts (filter ts r s.proposal.move.fromParty) s.proposal t time effective]

theorem instructions (r : Related ts xs ys) (c : Series K P I) (t : Moment) (time : t ∈ ts) (stages : List (Stage K P)) (eff : ∀ s ∈ stages, s.proposal.move.effective ∈ ts) :
    (replaceLetters c xs).possibleInstructions stages t =
      (replaceLetters c ys).possibleInstructions stages t := by
  have loop (acc : List (Review K P)) :
      List.forIn.loop (NoticePaths.step (replaceLetters c xs) t) stages acc =
      List.forIn.loop (NoticePaths.step (replaceLetters c ys) t) stages acc := by
    induction stages generalizing acc with
    | nil => rfl
    | cons s ss ih =>
      have eq : NoticePaths.step (replaceLetters c xs) t s acc =
          NoticePaths.step (replaceLetters c ys) t s acc := by
        unfold NoticePaths.step
        rw [reports ts r c t time s (eff s (.head _))]
      have rest := ih (fun x hx => eff x (.tail _ hx))
      simp only [List.forIn.loop,eq,rest]
  rw [NoticePaths.unfold_run,NoticePaths.unfold_run,loop]
  rfl

end Obligations.Audit.NoticeGrid
