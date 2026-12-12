import Audit.RedressRoster

/- Отдельная трактовка дела с исправлениями по GuaranteeCorrection.
Речь только о наличии отправленной версии на дату расчёта. -/
namespace Obligations.Audit.RedressVersions
open IndependentGuarantee Variation GuarantorLiability Presentation
variable {K P : Type}

theorem clock (t u : Moment) :
    (Commencement.When.atMoment t).covers (.atMoment u) = byTime u t := by
  apply Bool.eq_iff_iff.mpr
  simp [Commencement.When.covers,Commencement.When.day,byTime,Surety.Moment.before]
  split <;> omega

theorem visible (h : Corrections K P) (latest : Filing K P) (t : Moment) :
    byTime (h.versionAt latest (.atMoment t)).main.sent t = true ↔
      byTime latest.main.sent t = true ∨ ∃ r ∈ h.earlier, byTime r.version.main.sent t = true := by
  let step := fun (x : CorrectionRound K P) (acc : Filing K P) => Id.run do
    if !(Commencement.When.atMoment t).covers (.atMoment acc.main.sent) then
      return ForInStep.yield x.version
    return ForInStep.yield acc
  have loop (xs : List (CorrectionRound K P)) (acc : Filing K P) :
      byTime (List.forIn.loop (m := Id) step xs acc).main.sent t = true ↔
        byTime acc.main.sent t = true ∨ ∃ r ∈ xs, byTime r.version.main.sent t = true := by
    induction xs generalizing acc with
    | nil => simp [List.forIn.loop,pure]
    | cons x xs ih =>
      cases v : byTime acc.main.sent t
      · simpa [List.forIn.loop,step,clock,v,Id.run,pure,bind] using ih x.version
      · simpa [List.forIn.loop,step,clock,v,Id.run,pure,bind] using ih acc
  have eq := loop h.earlier.reverse latest
  have last {α : Type} (x y : α) (xs : List α) : x ∈ xs ++ [y] ↔ x = y ∨ x ∈ xs := by
    induction xs with
    | nil => simp
    | cons z zs ih => simp only [List.cons_append,List.mem_cons,ih,or_left_comm]
  have rev (r : CorrectionRound K P) (xs : List (CorrectionRound K P)) : r ∈ xs.reverse ↔ r ∈ xs := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.reverse_cons,last,ih]
  simp only [rev] at eq
  exact eq

variable [DecidableEq K]
theorem unchanged (c : Case K P) (t : Moment) (xs : List (Filing K P))
    (journal : c.filings = some xs) (raw : Filing K P) (m : raw ∈ xs)
    (clean : c.correction raw.main.guarantee raw.main.demand = .ok none) :
    sentBy c t raw = byTime raw.main.sent t := by
  let same := fun x : Filing K P => decide (x.main.guarantee = raw.main.guarantee) &&
    decide (x.main.demand = raw.main.demand)
  have mem : raw ∈ xs.filter same := by simp [List.mem_filter,same,m]
  unfold sentBy Case.filing
  rw [journal]
  cases eq : xs.filter same with
  | nil => rw [eq] at mem; contradiction
  | cons x rest =>
    dsimp only [same] at eq
    simp only [eq]
    cases rest with
    | nil =>
      simp [same,eq] at mem
      subst x
      simp only [clean]
      rfl
    | cons => rfl

private theorem bindValue {α β : Type} {v : Except IndependentGuarantee.Issue α}
    {k : α → Except IndependentGuarantee.Issue β} {z : β}
    (ok : (v >>= k) = .ok z) : ∃ x, k x = .ok z := by
  cases v with
  | error => contradiction
  | ok x => exact ⟨x,ok⟩

theorem corrected (c : Case K P) (t : Moment) (xs : List (Filing K P))
    (journal : c.filings = some xs) (raw : Filing K P) (m : raw ∈ xs)
    (h : Corrections K P) (chain : c.correction raw.main.guarantee raw.main.demand = .ok (some h))
    (row : Filing K P) (ok : c.filing raw.main.guarantee raw.main.demand (some (.atMoment t)) = .ok row) :
    sentBy c t raw = true ↔ byTime raw.main.sent t = true ∨
      ∃ r ∈ h.earlier, byTime r.version.main.sent t = true := by
  unfold sentBy
  rw [ok]
  have result : row = h.versionAt raw (.atMoment t) := by
    let same := fun x : Filing K P => decide (x.main.guarantee = raw.main.guarantee) &&
      decide (x.main.demand = raw.main.demand)
    have mem : raw ∈ xs.filter same := by simp [List.mem_filter,same,m]
    unfold Case.filing at ok
    rw [journal] at ok
    cases eq : xs.filter same with
    | nil => rw [eq] at mem; contradiction
    | cons x rest =>
      dsimp only [same] at eq
      simp only [eq] at ok
      cases rest with
      | cons => contradiction
      | nil =>
        simp [same,eq] at mem
        subst x
        simp only [chain,show ∀ (α β : Type) (x : α) (k : α → Except IndependentGuarantee.Issue β),
          (Except.ok x >>= k) = k x from fun _ _ _ _ => rfl] at ok
        obtain ⟨_,v⟩ := bindValue ok
        change Except.ok _ = Except.ok _ at v
        exact (Except.ok.inj v).symm
  rw [result]
  exact visible h raw t

end Obligations.Audit.RedressVersions
