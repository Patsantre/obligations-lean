import Audit.SeriesGrid

namespace Obligations.Audit.CalendarGrid
open ClaimTransfer ClaimTransfer.Defences MomentGrid NoticeGrid NoticeCalendar
open NoticeScenarios NoticeCopies NoticeDiagnosis
open Surety (Moment)
variable {D K P I : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]

def ground (q : Observation P) := match q.question with
  | .payee _ => q.cut
  | .timing g _ => g

variable (f : Case D K P I) (qs : List (Observation P))

def marks : List Moment :=
  f.through :: ((letters f.copies).map Notice.sent ++
    (f.evidence.awareness.map Awareness.learnedOfCompletion ++
      qs.bind fun q => q.cut :: ground q :: SeriesGrid.dates f.series q.cut))

def dates := (grid (marks f qs)).eraseDups

theorem included (q : Observation P) (hq : q ∈ qs) :
    q.cut ∈ marks f qs ∧ ground q ∈ marks f qs ∧
      ∀ t ∈ SeriesGrid.dates f.series q.cut, t ∈ marks f qs := by
  have add (t : Moment) (ht : t ∈ q.cut :: ground q :: SeriesGrid.dates f.series q.cut) :
      t ∈ marks f qs := by
    refine .tail _ ((ChoiceLossBook.mem_append ..).mpr (.inr
      ((ChoiceLossBook.mem_append ..).mpr (.inr ?_))))
    generalize f.series = c at ht ⊢
    induction qs with
    | nil => cases hq
    | cons x xs ih =>
      change t ∈ (x.cut :: ground x :: SeriesGrid.dates c x.cut) ++ _
      rw [ChoiceLossBook.mem_append]
      cases hq with
      | head => exact .inl ht
      | tail _ h => exact .inr (ih h)
  exact ⟨add _ (.head _),add _ (.tail _ (.head _)),fun t h => add t (.tail _ (.tail _ h))⟩

private theorem sameAnswer (q : Observation P) (a b : Except Issue (Advice K P))
    (d e : Except Problem NoticeDates) (eq : a = b)
    (bounds : d.map (fun x => x.admits (ground q)) = e.map (fun x => x.admits (ground q))) :
    let observe := fun (advice : Except Issue (Advice K P)) (dates : Except Problem NoticeDates) =>
      match advice with
      | .error why => Answer.gap (.transfer why)
      | .ok pay => match dates with
        | .error why => Answer.gap why
        | .ok ds => compareResult q.question ⟨pay,ds⟩
    observe a d = observe b e := by
  subst b
  cases a with
  | error _ => rfl
  | ok pay =>
    cases d <;> cases e <;> simp only [Except.map,Except.error.injEq,Except.ok.injEq] at bounds <;>
      try contradiction
    · cases bounds; rfl
    · cases q with
      | mk t kind =>
        cases kind <;> simp [compareResult,ground] at bounds ⊢
        rw [bounds]

theorem onLargerGrid (ts : List Moment) (contains : ∀ t ∈ marks f qs, t ∈ ts)
    (q : Observation P) (hq : q ∈ qs)
    (xs ys : List (Notice K P))
    (rel : Related ts (current f xs q.cut) (current f ys q.cut)) :
    inspect f xs q = inspect f ys q := by
  obtain ⟨time,test,all⟩ := included f qs q hq
  have aware : ∀ a ∈ f.evidence.awareness, a.learnedOfCompletion ∈ marks f qs := by
    intro a ha
    exact .tail _ ((ChoiceLossBook.mem_append ..).mpr (.inr
      ((ChoiceLossBook.mem_append ..).mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)))))
  have advice := SeriesGrid.advice _ f.series q.cut rel (fun t h => contains t (all t h)) (contains _ time)
  have bounds := SeriesGrid.dates_equal _ f.series q.cut rel
    (fun t h => contains t (all t h)) (contains _ time) f.evidence
    (fun a h => contains _ (aware a h)) _ (contains _ test)
  have same := sameAnswer q _ _ _ _ advice bounds
  unfold inspect
  split
  · rfl
  · simp only [evaluate,NoticeDefences.assess,Except.mapError,bind,Except.bind,pure,Except.pure]
    cases a : (replaceLetters f.series (current f xs q.cut)).adviceAt q.cut <;>
      cases b : (replaceLetters f.series (current f ys q.cut)).adviceAt q.cut <;>
      rw [a,b] at same <;> try exact same
    all_goals
      cases l : originalNoticeDates (replaceLetters f.series (current f xs q.cut)) q.cut f.evidence <;>
        cases m : originalNoticeDates (replaceLetters f.series (current f ys q.cut)) q.cut f.evidence <;>
        rw [l,m] at same <;> exact same

theorem sameObservation (q : Observation P) (hq : q ∈ qs)
    (xs ys : List (Notice K P))
    (rel : Related (marks f qs) (current f xs q.cut) (current f ys q.cut)) :
    inspect f xs q = inspect f ys q :=
  onLargerGrid f qs _ (fun _ h => h) q hq xs ys rel

theorem dedup (ts : List Moment) (cut : Moment) (xs ys : List (Notice K P))
    (h : Resolves cut ts xs ys) : Resolves cut ts.eraseDups xs ys := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    refine .cons ?_ ih
    simpa only [Resolution,PublicActRegister.erase_members] using r

theorem representative (xs : List (Notice K P))
    (h : Completion f.through (letters f.copies) xs) :
    ∃ ys, Resolves f.through (dates f qs) (letters f.copies) ys ∧
      ∀ q ∈ qs, inspect f xs q = inspect f ys q := by
  have sent (n) (hn : n ∈ letters f.copies) : n.sent ∈ marks f qs :=
    .tail _ ((ChoiceLossBook.mem_append ..).mpr (.inl (List.mem_map.mpr ⟨n,hn,rfl⟩)))
  obtain ⟨ys,r,_,each⟩ := NoticeGrid.reduce (marks f qs) _ _ _ h (.head _) sent
  exact ⟨ys,dedup _ _ _ _ r,fun q hq => sameObservation f qs q hq xs ys
    (each _ (included f qs q hq).1)⟩

def decideCase := diagnose f (dates f qs) qs

def Possible := ∃ xs, Completion f.through (letters f.copies) xs ∧
  ∀ q ∈ qs, Fits f xs (probe q)

def Impossible := ∀ xs, Completion f.through (letters f.copies) xs →
  ∃ q ∈ qs, inspect f xs q = .determined false

theorem exact (clean : Clean f) :
    (decideCase f qs = .compatible ↔ Possible f qs) ∧
    (decideCase f qs = .incompatible ↔ Impossible f qs) ∧
    (decideCase f qs = .unresolved ↔ ¬ Possible f qs ∧ ¬ Impossible f qs) := by
  obtain ⟨yes,no,unknown⟩ := classify f (dates f qs) qs clean
  have y : Success f (dates f qs) qs ↔ Possible f qs := by
    constructor
    · rintro ⟨xs,r,valid⟩
      exact ⟨xs,completion _ _ _ _ r,valid⟩
    · rintro ⟨xs,h,valid⟩
      obtain ⟨ys,r,same⟩ := representative f qs xs h
      refine ⟨ys,r,fun q hq => (agrees ..).mp ?_⟩
      exact (same q hq).symm.trans ((agrees ..).mpr (valid q hq))
  have n : Refuted f (dates f qs) qs ↔ Impossible f qs := by
    constructor
    · intro bad xs h
      obtain ⟨ys,r,same⟩ := representative f qs xs h
      obtain ⟨q,hq,err⟩ := bad ys r
      exact ⟨q,hq,(same q hq).trans err⟩
    · exact fun bad xs r => bad xs (completion _ _ _ _ r)
  rw [y,n] at unknown
  exact ⟨yes.trans y,no.trans n,unknown⟩

def probes (q : {q // q ∈ qs}) : Probe K P := probe q.val

theorem common (clean : Clean f) :
    decideCase f qs = .compatible ↔
      ∃ views, NoticeHistory.Consistent (fun q => (probes (K := K) qs q).cut)
        (letters f.copies) views ∧ ∀ q, NoticeHistory.Meets f (probes qs) q (views q) := by
  rw [(exact f qs clean).1,NoticeHistory.common]
  constructor
  · rintro ⟨xs,h,valid⟩
    exact ⟨xs,h,fun q => valid q.val q.property⟩
  · rintro ⟨xs,h,valid⟩
    exact ⟨xs,h,fun q hq => valid ⟨q,hq⟩⟩

end Obligations.Audit.CalendarGrid
