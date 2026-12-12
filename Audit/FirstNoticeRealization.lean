import Audit.DefenceNoticeWindows

namespace Obligations.Audit.FirstNoticeRealization
open ClaimTransfer.Defences DefenceNoticeWindows
open Surety (Moment)

private def next (t : Moment) : Moment := ⟨t.day,t.withinDay+1⟩

private theorem pin (t : Moment) (b : Option Moment) :
    (survives t b = true ∧ survives (next t) b = false) ↔ b = some t := by
  cases b with
  | none => simp [survives,Option.any]
  | some d =>
    cases d; cases t
    simp [survives,Option.any,next,Moment.before]
    omega

private theorem first_some (ts : List Moment) (t : Moment) :
    firstNotice ts = some t ↔ (∀ d ∈ ts, d.before t = false) ∧ t ∈ ts := by
  have eq := matches_exact ts [t] [next t] []
  simp [Matches] at eq
  rw [← pin,← eq]
  constructor
  · rintro ⟨valid,d,hd,early⟩
    have low := valid d hd
    have same : d = t := by
      cases d; cases t
      simp [Moment.before,next] at early low
      congr 1 <;> omega
    exact ⟨valid,same ▸ hd⟩
  · rintro ⟨valid,ht⟩
    exact ⟨valid,t,ht,by simp [next,Moment.before]⟩

private theorem first_none (ts : List Moment) : firstNotice ts = none ↔ ts = [] := by
  cases ts with
  | nil => simp [firstNotice]
  | cons t ts =>
    apply Iff.intro <;> intro no
    · exfalso
      have survivesNext : survives (next t) (firstNotice (t :: ts)) = true := by rw [no]; rfl
      have late := (survivesFirstNotice ..).mp survivesNext t (.head _)
      simp [next,Moment.before] at late
    · contradiction

/-- Возможность единой границы уведомления по выписке. Для спорного
письма достаточно одной нижней границы, допускающей указанную дату. -/
def possible (cut : Moment) (fixed starts : List Moment) : Option Moment → Bool
  | none => fixed.isEmpty
  | some t => fixed.all (fun d => !d.before t) &&
      (decide (t ∈ fixed) || (!cut.before t && starts.any (fun lo => !t.before lo)))

private theorem omitAll (cut : Moment) (starts : List Moment) : Deliveries cut starts [] := by
  induction starts with
  | nil => exact .nil
  | cons _ _ ih => exact .omit ih

private theorem single {cut lo t : Moment} (starts : List Moment) (member : lo ∈ starts)
    (lower : t.before lo = false) (visible : cut.before t = false) : Deliveries cut starts [t] := by
  induction starts with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact .received lower visible (omitAll ..)
    · exact .omit (ih tail)

private theorem visible {cut : Moment} {starts xs : List Moment} (h : Deliveries cut starts xs) :
    ∀ t ∈ xs, cut.before t = false := by
  induction h with
  | nil => simp
  | omit _ ih => exact ih
  | received _ bound _ ih => simpa [List.mem_cons] using And.intro bound ih

theorem possible_exact (cut : Moment) (fixed starts : List Moment) (boundary : Option Moment) :
    possible cut fixed starts boundary = true ↔
      ∃ xs, Deliveries cut starts xs ∧ firstNotice (fixed ++ xs) = boundary := by
  have parts (d : Moment) (a b : List Moment) : d ∈ a ++ b ↔ d ∈ a ∨ d ∈ b := by
    induction a with
    | nil => simp
    | cons x a ih => simp [List.mem_cons,ih,or_assoc]
  cases boundary with
  | none =>
    simp only [possible,first_none]
    cases fixed <;> simp [omitAll,List.isEmpty]
  | some t =>
    simp only [possible,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
      Bool.not_eq_true',decide_eq_true_eq,first_some]
    constructor
    · rintro ⟨valid,known | ⟨bound,lo,member,lower⟩⟩
      · exact ⟨[],omitAll ..,by simpa using And.intro valid known⟩
      · refine ⟨[t],single starts member lower bound,?_,List.mem_append_of_mem_right _ (.head _)⟩
        intro d hd
        rcases (parts ..).mp hd with base | singleton
        · exact valid d base
        · have eq : d = t := by simpa using singleton
          simp [eq,Moment.before]
    · rintro ⟨xs,h,valid,ht⟩
      refine ⟨fun d hd => valid d (List.mem_append_of_mem_left _ hd),?_⟩
      rcases (parts ..).mp ht with known | optional
      · exact Or.inl known
      · exact Or.inr ⟨visible h t optional,lowerBound h t optional⟩

end Obligations.Audit.FirstNoticeRealization
