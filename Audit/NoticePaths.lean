import Audit.NoticeCoherence

namespace Obligations.Audit.NoticePaths
open ClaimTransfer Consistency
open Surety (Moment)
open PublicActRegister (erase_members)
variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (c : Series K P I) (t : Moment)

def reports (s : Stage K P) : Except Issue (List (LinkReport K P)) := do
  let p := s.proposal
  let f := c.base
  let passed := s.finding.passes
  let letters := if passed then f.notices else f.notices.filter (fun n => n.sender = p.move.fromParty)
  let results ← if passed || s.finding.protectsAssignorNotice then noticeResults letters p t f.proofs
                else pure [{}]
  let hasDocuments := f.proofs.any (·.supports p t)
  return results.map (fun n => ⟨p.id,p.move.toParty,n.state != .absent,passed,
    n.state = .effective || hasDocuments,n.elapsed⟩)

private theorem populated (s : Stage K P) (xs : List (LinkReport K P))
    (ok : reports c t s = .ok xs) : ∃ x, x ∈ xs := by
  unfold reports at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · contradiction
    · rename_i ys h
      cases ok
      cases ys with
      | nil => exact False.elim (NoticeCoherence.nonempty _ _ _ _ _ h rfl)
      | cons a rest => exact ⟨_,.head _⟩
  · cases ok; exact ⟨_,.head _⟩

inductive Path : List (Stage K P) → List (LinkReport K P) → Prop where
  | nil : Path [] []
  | skip {s stages rows} : t.before s.proposal.move.effective = true →
      Path stages rows → Path (s::stages) rows
  | read {s stages rows xs x} : t.before s.proposal.move.effective = false →
      reports c t s = .ok xs → x ∈ xs → Path stages rows → Path (s::stages) (x::rows)

def step (s : Stage K P) (states : List (Review K P)) :
    Except Issue (ForInStep (List (Review K P))) := do
  if t.before s.proposal.move.effective then return .yield states
  let xs ← reports c t s
  return .yield (states.bind fun r => xs.map r.read).eraseDups

def start : Review K P := {advice := {notifiedPayee := c.base.claim.creditor}}

theorem unfold_run (stages : List (Stage K P)) :
    c.possibleInstructions stages t = (do
      let states ← List.forIn.loop (step c t) stages [start c]
      return (states.map Review.advice).eraseDups) := by rfl

private theorem expand (states : List (Review K P)) (xs : List (LinkReport K P)) (r : Review K P) :
    r ∈ (states.bind fun a => xs.map a.read).eraseDups ↔
      ∃ a ∈ states, ∃ x ∈ xs, a.read x = r := by
  rw [erase_members]
  induction states with
  | nil => simp [List.bind]
  | cons a rest ih =>
    change r ∈ xs.map a.read ++ (rest.bind fun b => xs.map b.read) ↔ _
    rw [ChoiceLossBook.mem_append,ih,List.mem_map]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨a,.inl rfl,h⟩
      · exact ⟨b,.inr hb,h⟩
    · rintro ⟨b,(rfl|hb),h⟩
      · exact .inl h
      · exact .inr ⟨b,hb,h⟩

private theorem loop (stages : List (Stage K P)) (states out : List (Review K P))
    (ok : List.forIn.loop (step c t) stages states = .ok out) :
    (∃ rows, Path c t stages rows) ∧
    ∀ r, r ∈ out ↔ ∃ a ∈ states, ∃ rows, Path c t stages rows ∧ rows.foldl Review.read a = r := by
  induction stages generalizing states with
  | nil =>
    simp [List.forIn.loop,pure,Except.pure] at ok
    subst out
    refine ⟨⟨[],.nil⟩,fun r => ⟨fun h => ⟨r,h,[],.nil,rfl⟩,?_⟩⟩
    rintro ⟨a,ha,rows,path,rfl⟩
    cases path
    exact ha
  | cons s rest ih =>
    cases time : t.before s.proposal.move.effective with
    | true =>
      have next : step c t s states = .ok (.yield states) := by simp [step,time,pure,Except.pure]
      simp only [List.forIn.loop,next,bind,Except.bind] at ok
      obtain ⟨⟨rows,h⟩,exactly⟩ := ih states ok
      refine ⟨⟨rows,.skip time h⟩,fun r => ?_⟩
      rw [exactly]
      constructor
      · rintro ⟨a,ha,z,p,e⟩
        exact ⟨a,ha,z,.skip time p,e⟩
      · rintro ⟨a,ha,z,p,e⟩
        cases p with
        | skip _ q => exact ⟨a,ha,z,q,e⟩
        | read h _ _ _ => simp [time] at h
    | false =>
      cases read : reports c t s with
      | error err =>
        have bad : step c t s states = .error err := by simp [step,time,read,bind,Except.bind,pure,Except.pure]
        simp [List.forIn.loop,bad,bind,Except.bind] at ok
      | ok xs =>
        let updated := (states.bind fun a => xs.map a.read).eraseDups
        have next : step c t s states = .ok (.yield updated) := by
          simp [step,time,read,bind,Except.bind,pure,Except.pure,updated]
        simp only [List.forIn.loop,next,bind,Except.bind] at ok
        obtain ⟨⟨rows,h⟩,exactly⟩ := ih updated ok
        obtain ⟨x,hx⟩ := populated c t s xs read
        refine ⟨⟨x::rows,.read time read hx h⟩,fun r => ?_⟩
        rw [exactly]
        constructor
        · rintro ⟨b,hb,z,p,e⟩
          obtain ⟨a,ha,y,hy,rfl⟩ := (expand states xs b).mp hb
          exact ⟨a,ha,y::z,.read time read hy p,e⟩
        · rintro ⟨a,ha,z,p,e⟩
          cases p with
          | skip h _ => simp [time] at h
          | @read _ _ zs ys y _ eq hy q =>
            cases Except.ok.inj (read.symm.trans eq)
            exact ⟨a.read y,(expand ..).mpr ⟨a,ha,y,hy,rfl⟩,zs,q,e⟩

def answer (rows : List (LinkReport K P)) := (rows.foldl Review.read (start c)).advice

theorem exact_paths (stages : List (Stage K P)) (out : List (Advice K P))
    (ok : c.possibleInstructions stages t = .ok out) :
    (∃ rows, Path c t stages rows) ∧
    ∀ a, a ∈ out ↔ ∃ rows, Path c t stages rows ∧ answer c rows = a := by
  rw [unfold_run] at ok
  cases h : List.forIn.loop (step c t) stages [start c] with
  | error _ => simp [h,bind,Except.bind] at ok
  | ok states =>
    simp [h,bind,Except.bind,pure,Except.pure] at ok
    subst out
    obtain ⟨somePath,mem⟩ := loop c t stages _ states h
    refine ⟨somePath,fun a => ?_⟩
    rw [erase_members,List.mem_map]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨b,hb,rows,p,rfl⟩ := (mem r).mp hr
      simp at hb
      subst b
      exact ⟨rows,p,rfl⟩
    · rintro ⟨rows,p,rfl⟩
      exact ⟨_,(mem _).mpr ⟨_,.head _,rows,p,rfl⟩,rfl⟩

def Certified (rows : List (LinkReport K P)) (a : Advice K P) :=
  ((∀ x ∈ rows, x.notified = false) ∧ a = (start c).advice) ∨
    ∃ before last after, rows = before ++ [last] ++ after ∧ last.notified = true ∧
      (∀ x ∈ after, x.notified = false) ∧
      Composition.Witness AssignmentNoticeConsistency.model
        ⟨⟨c.base.claim.creditor,before,last,after⟩,t,t,()⟩ a

private theorem decompose (rows : List (LinkReport K P)) :
    (∀ x ∈ rows, x.notified = false) ∨
      ∃ before last after, rows = before ++ [last] ++ after ∧ last.notified = true ∧
        ∀ x ∈ after, x.notified = false := by
  induction rows with
  | nil => exact .inl (by simp)
  | cons y ys ih =>
    rcases ih with silent|⟨before,last,after,rfl,yes,no⟩
    · cases h : y.notified with
      | false =>
        left
        intro x hx
        cases hx with
        | head => exact h
        | tail _ mem => exact silent x mem
      | true => exact .inr ⟨[],y,ys,rfl,h,silent⟩
    · exact .inr ⟨y::before,last,after,rfl,yes,no⟩

theorem certified_iff (rows : List (LinkReport K P)) (a : Advice K P) :
    Certified c t rows a ↔ answer c rows = a := by
  constructor
  · rintro (⟨silent,rfl⟩|⟨before,last,after,rfl,_,_,w⟩)
    · exact AssignmentNoticeConsistency.silent_suffix rows _ silent
    · exact w.2 () () (.instruction _) rfl
  · rintro rfl
    rcases decompose rows with silent|⟨before,last,after,rfl,yes,no⟩
    · exact .inl ⟨silent,AssignmentNoticeConsistency.silent_suffix rows _ silent⟩
    let a : Assessment (AssignmentNoticeConsistency.History K P) Unit :=
      ⟨⟨c.base.claim.creditor,before,last,after⟩,t,t,()⟩
    obtain ⟨o,w⟩ := AssignmentNoticeConsistency.notice_realizable a ⟨yes,no⟩
    have e : answer c (before ++ [last] ++ after) = o := w.2 () () (.instruction _) rfl
    exact Or.inr ⟨before,last,after,rfl,yes,no,e.symm ▸ w⟩

variable [DecidableEq I]

theorem history (out : List (Advice K P)) (ok : c.possibleAdviceAt t = .ok out) :
    ∃ stages, c.transfersAt t = .ok (stages.filter fun s => s.finding.passes) ∧
      (∃ rows, Path c t stages rows) ∧
      ∀ a, a ∈ out ↔ ∃ rows, Path c t stages rows ∧ Certified c t rows a := by
  simp only [Series.possibleAdviceAt,bind,Except.bind] at ok
  split at ok
  · contradiction
  rename_i state run
  obtain ⟨nonempty,mem⟩ := exact_paths c t state.stages out ok
  refine ⟨state.stages,?_,nonempty,fun a => ?_⟩
  · simp [Series.transfersAt,run,bind,Except.bind,pure,Except.pure]
  · simp only [certified_iff,mem]

end Obligations.Audit.NoticePaths
