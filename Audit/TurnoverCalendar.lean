import Audit.PairTurnover
import Audit.CalendarGrid

namespace Obligations.Audit.TurnoverCalendar
open ClaimTransfer Bargain NoticeCalendar NoticeScenarios NoticeDiagnosis NoticeCopies
open Surety (Moment)
variable {D K P I : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]

structure Request (K P : Type) (face : Nat) where
  cut : Moment
  accepts : ChainState K P face → Turnover → Option Bool

variable (f : Case D K P I) (ev : List (Attribution K P))
abbrev Test := Request K P f.series.base.claim.quantity

def ledger (xs : List (Notice K P)) (t : Moment) :=
  (replaceLetters f.series (current f xs t)).atTime t

def check (xs : List (Notice K P)) (q : Test f) : Option Bool := do
  if f.through.before q.cut then none else
    let s ← (ledger f xs q.cut).toOption
    let o ← (PairTurnover.compute f.series.base s ev f.through).toOption
    q.accepts s o

def Meets (A : Type) (xs : List (Notice K P)) (q : Test f) :=
  f.through.before q.cut = false ∧
  ∃ s o, ledger f xs q.cut = .ok s ∧
    PairTurnover.Certified f.series.base s ev f.through A q.cut o ∧
    q.accepts s o = some true

theorem checked (A : Type) (xs : List (Notice K P)) (q : Test f) :
    check f ev xs q = some true ↔ Meets f ev A xs q := by
  simp only [Meets,← PairTurnover.exact,check]
  cases t : f.through.before q.cut <;> simp [t]
  cases ledger f xs q.cut with
  | error _ => simp [Except.toOption]
  | ok s =>
    cases e : PairTurnover.compute f.series.base s ev f.through <;>
      simp [Except.toOption,e]

variable (qs : List (Observation P)) (rs : List (Test f))

def marks := CalendarGrid.marks f qs ++
  (rs.bind fun q => q.cut :: TraceGrid.stamps f.series q.cut)

def dates := (MomentGrid.grid (marks f qs rs)).eraseDups

def answer : Answer → Option Bool
  | .determined b => some b
  | _ => none

def results (xs : List (Notice K P)) :=
  qs.map (fun q => answer (inspect f xs q)) ++ rs.map (check f ev xs)

private theorem appended {α : Type} {a b c d : List α} (l : a = b) (r : c = d) :
    a ++ c = b ++ d := by rw [l,r]

private theorem mapped {α β : Type} (ls : List α) (a b : α → β)
    (same : ∀ i ∈ ls, a i = b i) : ls.map a = ls.map b := by
  induction ls with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons,List.map_cons,same i (.head _),ih (fun j h => same j (.tail _ h))]

private theorem contains {α β : Type} (ls : List α) (g : α → List β)
    (q : α) (hq : q ∈ ls) (t : β) (ht : t ∈ g q) : t ∈ ls.bind g := by
  induction ls with
  | nil => cases hq
  | cons i rest ih =>
    apply (ChoiceLossBook.mem_append ..).mpr
    cases hq with
    | head => exact .inl ht
    | tail _ h => exact .inr (ih h)

theorem representative (xs : List (Notice K P))
    (h : Completion f.through (letters f.copies) xs) :
    ∃ ys, Resolves f.through (dates f qs rs) (letters f.copies) ys ∧
      results f ev qs rs xs = results f ev qs rs ys := by
  have more : ∀ t ∈ CalendarGrid.marks f qs, t ∈ marks f qs rs :=
    fun _ ht => (ChoiceLossBook.mem_append ..).mpr (.inl ht)
  have sent (n : Notice K P) (hn : n ∈ letters f.copies) : n.sent ∈ marks f qs rs :=
    more _ (.tail _ ((ChoiceLossBook.mem_append ..).mpr (.inl (List.mem_map.mpr ⟨n,hn,rfl⟩))))
  obtain ⟨ys,r,_,each⟩ := NoticeGrid.reduce (marks f qs rs) _ _ _ h (more _ (.head _)) sent
  refine ⟨ys,CalendarGrid.dedup _ _ _ _ r,?_⟩
  unfold results
  refine appended ?_ ?_
  · refine mapped _ _ _ ?_
    intro q hq
    exact congrArg answer (CalendarGrid.onLargerGrid f qs _ more q hq _ _
      (each _ (more _ (CalendarGrid.included f qs q hq).1)))
  · refine mapped _ _ _ ?_
    intro q hq
    have mem (t : Moment) (ht : t ∈ q.cut :: TraceGrid.stamps f.series q.cut) :
        t ∈ marks f qs rs := by
      apply (ChoiceLossBook.mem_append ..).mpr
      exact .inr (contains rs (fun x => x.cut :: TraceGrid.stamps f.series x.cut) q hq t ht)
    have eq : ledger f xs q.cut = ledger f ys q.cut :=
      (TraceGrid.account _ f.series (each _ (mem _ (.head _))) q.cut
        (fun _ ht => mem _ (.tail _ ht))).1
    unfold check
    rw [eq]
    rfl

def Possible (A : Type) := ∃ xs, Completion f.through (letters f.copies) xs ∧
  (∀ q ∈ qs, Fits f xs (probe q)) ∧ ∀ q ∈ rs, Meets f ev A xs q

def Refuted := ∀ xs, Completion f.through (letters f.copies) xs →
  some false ∈ results f ev qs rs xs

def search : Verdict :=
  if f.series.base.notices ≠ f.copies.map Prod.snd then .wrongFile
  else if !EvidenceCopies.check (f.copies.map encode) then .inconsistentCopies
  else
    let cs := scenarios f.through (dates f qs rs) (letters f.copies)
    if cs.any (fun xs => (results f ev qs rs xs).all (fun b => decide (b = some true))) then
      .compatible
    else if cs.any (fun xs => decide (some false ∉ results f ev qs rs xs)) then
      .unresolved
    else .incompatible

theorem finite (p : List (Option Bool) → Prop) :
    (∃ xs ∈ scenarios f.through (dates f qs rs) (letters f.copies), p (results f ev qs rs xs)) ↔
      ∃ xs, Completion f.through (letters f.copies) xs ∧ p (results f ev qs rs xs) := by
  constructor
  · rintro ⟨xs,h,ok⟩
    exact ⟨xs,completion _ _ _ _ ((NoticeScenarios.exact ..).mp h),ok⟩
  · rintro ⟨xs,h,ok⟩
    obtain ⟨ys,r,same⟩ := representative f ev qs rs xs h
    rw [same] at ok
    exact ⟨ys,(NoticeScenarios.exact ..).mpr r,ok⟩

private theorem answered (a : Answer) : answer a = some true ↔ a = .determined true := by
  cases a <;> simp [answer]

theorem all_true (A : Type) (xs : List (Notice K P)) :
    (∀ b ∈ results f ev qs rs xs, b = some true) ↔
      (∀ q ∈ qs, Fits f xs (probe q)) ∧ ∀ q ∈ rs, Meets f ev A xs q := by
  simp only [results,ChoiceLossBook.mem_append,List.mem_map,← checked,← agrees,← answered]
  constructor
  · intro h
    exact ⟨fun q m => h _ (.inl ⟨q,m,rfl⟩),fun q m => h _ (.inr ⟨q,m,rfl⟩)⟩
  · rintro ⟨l,r⟩ _ (⟨q,m,rfl⟩|⟨q,m,rfl⟩)
    · exact l q m
    · exact r q m

theorem exact (A : Type) (clean : Clean f) :
    (search f ev qs rs = .compatible ↔ Possible f ev qs rs A) ∧
    (search f ev qs rs = .incompatible ↔ Refuted f ev qs rs) ∧
    (search f ev qs rs = .unresolved ↔ ¬ Possible f ev qs rs A ∧ ¬ Refuted f ev qs rs) := by
  let cs := scenarios f.through (dates f qs rs) (letters f.copies)
  have yes : cs.any (fun xs => (results f ev qs rs xs).all (fun b => decide (b = some true))) = true ↔
      Possible f ev qs rs A := by
    simp only [cs,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
    rw [finite f ev qs rs (fun bs => ∀ b ∈ bs, b = some true)]
    simp only [all_true f ev qs rs A,Possible]
  have unknown : cs.any (fun xs => decide (some false ∉ results f ev qs rs xs)) = true ↔
      ¬ Refuted f ev qs rs := by
    simp only [cs,List.any_eq_true,decide_eq_true_eq]
    rw [finite f ev qs rs (fun bs => some false ∉ bs)]
    simp [Refuted,Classical.not_forall]
  have excl (a : Possible f ev qs rs A) (b : Refuted f ev qs rs) : False := by
    obtain ⟨xs,h,all⟩ := a
    have err := (all_true f ev qs rs A xs).mpr all _ (b xs h)
    contradiction
  simp only [search,clean.1,ne_eq,not_true_eq_false,if_false,(EvidenceCopies.check_exact _).mpr clean.2,
    Bool.not_true,Bool.false_eq_true]
  dsimp [cs] at yes unknown
  by_cases a : Possible f ev qs rs A
  · simp only [if_pos (yes.mpr a)]
    simp [a]; exact excl a
  simp only [if_neg (mt yes.mp a)]
  by_cases b : Refuted f ev qs rs
  · simp only [if_neg (mt unknown.mp (fun h => h b))]
    simp [a,b]
  · simp only [if_pos (unknown.mpr b)]
    simp [a,b]

end Obligations.Audit.TurnoverCalendar
