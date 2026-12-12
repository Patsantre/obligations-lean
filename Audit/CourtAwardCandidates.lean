import Audit.CourtCappedHistory

namespace Obligations.Audit.CourtAwardCandidates
open Consistency CourtOffsetConsistency CourtAwardEvidence CourtAwardRange CourtCappedAward CourtCappedHistory Damages

variable [DecidableEq K] [DecidableEq P]

structure Row (K P : Type) where
  cut : Cut K P
  range : Awards

def prepare (h : Hearing K P) (terms : TariffFile K P) (c : Cut K P) : Except (Issue K) (Row K P) := do
  let v := c.view h
  let range ← available v terms c.file
  checkFacts v terms
  if c.file.completeThrough.before c.cut then throw .incomplete
  return ⟨c,range⟩

inductive Verdict (K : Type) where
  | confirmed | excluded | pending (issue : Issue K)
  deriving DecidableEq

def inside : Awards → Nat → Bool
  | .openMinimum,_ => false
  | .interval lo hi,n => decide (lo ≤ n ∧ n ≤ hi)

theorem inside_exact (r : Awards) (n : Nat) : inside r n = true ↔ r.admits (some n) := by
  cases r <;> simp [inside,Awards.admits]

def assess (h : Hearing K P) (row : Row K P) (n : Nat) : Verdict K :=
  if inside row.range n then
    match balancesAt (row.cut.view h).assessment row.cut.file n with
    | .error issue => .pending issue
    | .ok (p,d) => if p+d = row.cut.total then .confirmed else .excluded
  else .excluded

theorem assess_exact (h : Hearing K P) (terms : TariffFile K P) (c : Cut K P)
    (ready : prepare h terms c = .ok row) (n : Nat) :
    assess h row n = .confirmed ↔ c.explains h terms n := by
  unfold prepare at ready
  cases range : available (c.view h) terms c.file <;> simp only [range,bind,Except.bind] at ready
  case ok r =>
    cases facts : checkFacts (c.view h) terms <;> simp only [facts,bind,Except.bind] at ready
    case ok u =>
      cases u
      split at ready
      · contradiction
      · cases ready
        have law := numeric_available (c.view h) terms c.file facts range n
        unfold assess Cut.explains
        simp only
        cases status : inside r n with
        | false =>
          have no : ¬ r.admits (some n) := by simp [← inside_exact,status]
          constructor
          · intro bad; contradiction
          · intro bad; exact False.elim (no (law.mpr ⟨bad.1,bad.2.1,bad.2.2.1⟩))
        | true =>
          obtain ⟨t,j,f⟩ := law.mp ((inside_exact ..).mp status)
          simp only [status,if_true,t,j,f,true_and]
          cases b : balancesAt (c.view h).assessment c.file n with
          | error e => simp
          | ok pair =>
            rcases pair with ⟨p,d⟩
            by_cases eq : p+d = c.total
            · simp only [eq,if_true,true_iff]
              exact ⟨f,p,d,rfl,eq⟩
            · simp [eq]

/-- Для одного кандидата опровергающая ведомость достаточна даже при
пробеле на другой дате. Среди нерешённых вопросов сохраняется первый. -/
def combine : Verdict K → Verdict K → Verdict K
  | .excluded,_ | _,.excluded => .excluded
  | .pending e,_ | _,.pending e => .pending e
  | .confirmed,.confirmed => .confirmed

def verdict (h : Hearing K P) (n : Nat) : List (Row K P) → Verdict K
  | [] => .confirmed
  | row :: rest => combine (assess h row n) (verdict h n rest)

theorem verdict_exact (h : Hearing K P) (n : Nat) (rows : List (Row K P)) :
    verdict h n rows = .confirmed ↔ ∀ r ∈ rows, assess h r n = .confirmed := by
  induction rows with
  | nil => simp [verdict]
  | cons r rs ih =>
    rw [List.forall_mem_cons,← ih]
    simp only [verdict]
    cases assess h r n <;> cases verdict h n rs <;> simp [combine]

theorem excluded_exact (h : Hearing K P) (n : Nat) (rows : List (Row K P)) :
    verdict h n rows = .excluded ↔ ∃ r ∈ rows, assess h r n = .excluded := by
  induction rows with
  | nil => simp [verdict]
  | cons r rs ih =>
    simp only [verdict,List.mem_cons,or_imp,exists_or,or_and_right,exists_eq_left,← ih]
    cases assess h r n <;> cases verdict h n rs <;> simp [combine]

private def consecutive (lo : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => lo :: consecutive (lo+1) k

private theorem consecutive_exact (lo k n : Nat) :
    n ∈ consecutive lo k ↔ lo ≤ n ∧ n < lo+k := by
  induction k generalizing lo with
  | zero => simp [consecutive]
  | succ k ih => simp only [consecutive,List.mem_cons,ih]; omega

def amounts : Awards → List Nat
  | .openMinimum => []
  | .interval lo hi => consecutive lo (hi+1-lo)

theorem amounts_exact (r : Awards) (n : Nat) : n ∈ amounts r ↔ r.admits (some n) := by
  cases r with
  | openMinimum => simp [amounts,Awards.admits]
  | interval lo hi =>
    simp only [amounts,consecutive_exact,Awards.admits]
    omega

private def prepareRows (h : Hearing K P) (terms : TariffFile K P) :
    List (Cut K P) → Except (Issue K) (List (Row K P))
  | [] => .ok []
  | c :: rest => do
    let row ← prepare h terms c
    let rows ← prepareRows h terms rest
    return row :: rows

private theorem ready_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (ok : prepareRows h terms cuts = .ok rows) (n : Nat) :
    (∀ row ∈ rows, assess h row n = .confirmed) ↔ ∀ c ∈ cuts, c.explains h terms n := by
  induction cuts generalizing rows with
  | nil => cases ok; simp
  | cons c cs ih =>
    cases head : prepare h terms c with
    | error e => simp [prepareRows,head,bind,Except.bind] at ok
    | ok r =>
      cases tail : prepareRows h terms cs with
      | error e => simp [prepareRows,head,tail,bind,Except.bind] at ok
      | ok rs =>
        simp [prepareRows,head,tail,bind,Except.bind,pure,Except.pure] at ok
        subst rows
        simp only [List.forall_mem_cons,assess_exact h terms c head,ih tail]

structure Review (K : Type) where
  range : Awards
  outcomes : List (Nat × Verdict K)

def candidates (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P)) : Except (Issue K) (Review K) := do
  let rows ← prepareRows h terms cuts
  let a := h.assessment
  let range := awards a.history.accrued.amount a.history.floor a.reading
  return ⟨range,(amounts range).map (fun n => (n,verdict h n rows))⟩

/-- Успешная проверка всего дела удостоверяет исходные факты суда
и тарифа на каждой включённой дате. -/
theorem candidates_facts (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (ok : candidates h terms cuts = .ok result) :
    ∀ c ∈ cuts, checkFacts (c.view h) terms = .ok () := by
  have one (c : Cut K P) (r : Row K P) (ready : prepare h terms c = .ok r) :
      checkFacts (c.view h) terms = .ok () := by
    cases v : available (c.view h) terms c.file <;>
      cases f : checkFacts (c.view h) terms <;> simp_all [prepare,v,f,bind,Except.bind]
  have each (cs : List (Cut K P)) (rs : List (Row K P)) (ready : prepareRows h terms cs = .ok rs) :
      ∀ c ∈ cs, checkFacts (c.view h) terms = .ok () := by
    induction cs generalizing rs with
    | nil => simp
    | cons c cs ih =>
      cases x : prepare h terms c <;> cases xs : prepareRows h terms cs <;>
        simp [prepareRows,x,xs,bind,Except.bind] at ready
      exact List.forall_mem_cons.mpr ⟨one _ _ x,ih _ xs⟩
  cases ready : prepareRows h terms cuts with
  | error e => simp [candidates,ready,bind,Except.bind] at ok
  | ok rs => exact each _ _ ready

theorem candidates_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (ok : candidates h terms cuts = .ok results) (n : Nat) :
    (n,Verdict.confirmed) ∈ results.outcomes ↔
      (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading).admits (some n) ∧
      ∀ c ∈ cuts, c.explains h terms n := by
  cases ready : prepareRows h terms cuts with
  | error e => simp [candidates,ready,bind,Except.bind] at ok
  | ok rows =>
    simp [candidates,ready,bind,Except.bind,pure,Except.pure] at ok
    subst results
    simp [List.mem_map,amounts_exact,verdict_exact,ready_exact h terms cuts ready]
    constructor
    · rintro ⟨_,admitted,rfl,all⟩; exact ⟨admitted,all⟩
    · rintro ⟨admitted,all⟩; exact ⟨n,admitted,rfl,all⟩

/-- Оценка кандидата на отдельном срезе с теми же проверками документов,
что и при проверке дела целиком. -/
def cutVerdict (h : Hearing K P) (terms : TariffFile K P) (n : Nat) (c : Cut K P) :=
  (prepare h terms c).map fun row => assess h row n

/-- При успешно подготовленной ведомости отрицательный вывод имеет
проверяемое основание в диапазоне присуждения или в сумме двух остатков. -/
theorem cut_exclusion_reason (h : Hearing K P) (terms : TariffFile K P) (c : Cut K P)
    (ready : prepare h terms c = .ok row) (n : Nat) :
    cutVerdict h terms n c = .ok .excluded ↔
      ¬ row.range.admits (some n) ∨ ∃ p d,
        balancesAt (row.cut.view h).assessment row.cut.file n = .ok (p,d) ∧ p+d ≠ row.cut.total := by
  simp only [cutVerdict,ready,Except.map,Except.ok.injEq,assess]
  cases active : inside row.range n with
  | false =>
    have outside : ¬ row.range.admits (some n) := by rw [← inside_exact,active]; decide
    simp [outside]
  | true =>
    have admitted := (inside_exact ..).mp active
    simp only [if_true,admitted,not_true_eq_false,false_or]
    cases read : balancesAt (row.cut.view h).assessment row.cut.file n with
    | error e => simp
    | ok pair =>
      rcases pair with ⟨p,d⟩
      by_cases total : p+d = row.cut.total <;> simp [total]
      exact ⟨p,d,⟨rfl,rfl⟩,total⟩

private def rejects : Except (Issue K) (Verdict K) → Bool
  | .ok .excluded => true
  | _ => false

private theorem rejects_exact (v : Except (Issue K) (Verdict K)) :
    rejects v = true ↔ v = .ok .excluded := by
  cases v with
  | error => simp [rejects]
  | ok v => cases v <;> simp [rejects]

private def pendingIssue : Except (Issue K) (Verdict K) → Option (Issue K)
  | .ok (.pending e) => some e
  | _ => none

private theorem pendingIssue_exact (v : Except (Issue K) (Verdict K)) :
    pendingIssue v = some issue ↔ v = .ok (.pending issue) := by
  cases v with
  | error => simp [pendingIssue]
  | ok v => cases v <;> simp [pendingIssue]

/-- Первая дата в порядке предъявленных срезов с нерешённым вопросом.
Ошибка подготовки всего дела проверяется вызывающим кодом отдельно. -/
def firstGap (h : Hearing K P) (terms : TariffFile K P) (n : Nat)
    (cuts : List (Cut K P)) : Option (Cut K P × Issue K) :=
  cuts.foldr (fun c rest => match pendingIssue (cutVerdict h terms n c) with
    | some e => some (c,e)
    | none => rest) none

private theorem firstGap_cons (h : Hearing K P) (terms : TariffFile K P) (n : Nat)
    (c : Cut K P) (cs : List (Cut K P)) :
    firstGap h terms n (c :: cs) = match pendingIssue (cutVerdict h terms n c) with
      | some e => some (c,e)
      | none => firstGap h terms n cs := rfl

theorem firstGap_sound (h : Hearing K P) (terms : TariffFile K P) (n : Nat)
    (cuts : List (Cut K P)) (found : firstGap h terms n cuts = some (c,issue)) :
    c ∈ cuts ∧ cutVerdict h terms n c = .ok (.pending issue) := by
  induction cuts with
  | nil => cases found
  | cons x xs ih =>
    rw [firstGap_cons] at found
    split at found
    · cases found; exact ⟨.head _,(pendingIssue_exact _).mp (by assumption)⟩
    · obtain ⟨mem,why⟩ := ih found
      exact ⟨.tail _ mem,why⟩

private theorem verdict_by_cuts (h : Hearing K P) (terms : TariffFile K P) (n : Nat)
    (cuts : List (Cut K P)) (prepared : prepareRows h terms cuts = .ok rows) :
    verdict h n rows =
      if cuts.any (fun c => rejects (cutVerdict h terms n c)) then .excluded
      else match firstGap h terms n cuts with
        | some (_,issue) => .pending issue
        | none => .confirmed := by
  induction cuts generalizing rows with
  | nil => cases prepared; rfl
  | cons c cs ih =>
    cases x : prepare h terms c <;> cases xs : prepareRows h terms cs <;>
      simp [prepareRows,x,xs,bind,Except.bind,pure,Except.pure] at prepared
    subst rows
    rename_i r rs
    have head : cutVerdict h terms n c = .ok (assess h r n) := by simp [cutVerdict,x,Except.map]
    rw [verdict,ih xs,List.any_cons,firstGap_cons,head]
    cases assess h r n <;> cases cs.any (fun c => rejects (cutVerdict h terms n c)) <;>
      cases firstGap h terms n cs <;> rfl

private theorem amount_verdict_mem (h : Hearing K P) (rows : List (Row K P)) (range : Awards)
    (n : Nat) (v : Verdict K) : (n,v) ∈ (amounts range).map (fun m => (m,verdict h m rows)) ↔
      range.admits (some n) ∧ verdict h n rows = v := by
  constructor
  · intro mem
    obtain ⟨m,hm,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,v⟩ := Prod.mk.inj eq
    exact ⟨(amounts_exact ..).mp hm,v⟩
  · rintro ⟨hn,v⟩
    exact List.mem_map.mpr ⟨n,(amounts_exact ..).mpr hn,by rw [v]⟩

theorem pending_cut_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (checked : candidates h terms cuts = .ok result) (n : Nat) (issue : Issue K) :
    (n,Verdict.pending issue) ∈ result.outcomes ↔ result.range.admits (some n) ∧
      (∀ c ∈ cuts, cutVerdict h terms n c ≠ .ok .excluded) ∧
      ∃ c, firstGap h terms n cuts = some (c,issue) := by
  cases ready : prepareRows h terms cuts with
  | error e => simp [candidates,ready,bind,Except.bind] at checked
  | ok rows =>
    simp [candidates,ready,bind,Except.bind,pure,Except.pure] at checked
    subst result
    rw [amount_verdict_mem,verdict_by_cuts h terms n cuts ready]
    cases veto : cuts.any (fun c => rejects (cutVerdict h terms n c)) with
    | true =>
      obtain ⟨c,mem,no⟩ := List.any_eq_true.mp veto
      have excl := (rejects_exact _).mp no
      simp [show ¬ (∀ c ∈ cuts, cutVerdict h terms n c ≠ .ok .excluded) from fun all => all c mem excl]
    | false =>
      have clear : ∀ c ∈ cuts, cutVerdict h terms n c ≠ .ok .excluded := by
        intro c mem no
        have : cuts.any (fun c => rejects (cutVerdict h terms n c)) = true := List.any_eq_true.mpr
          ⟨c,mem,(rejects_exact _).mpr no⟩
        rw [veto] at this
        contradiction
      cases gap : firstGap h terms n cuts with
      | none => simp [clear]
      | some pair => rcases pair with ⟨c,e⟩; simp [clear]; exact fun _ _ => clear

theorem excluded_cut_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (checked : candidates h terms cuts = .ok result) (n : Nat) :
    (n,Verdict.excluded) ∈ result.outcomes ↔ result.range.admits (some n) ∧
      ∃ c ∈ cuts, cutVerdict h terms n c = .ok .excluded := by
  cases ready : prepareRows h terms cuts with
  | error e => simp [candidates,ready,bind,Except.bind] at checked
  | ok rows =>
    simp [candidates,ready,bind,Except.bind,pure,Except.pure] at checked
    subst result
    rw [amount_verdict_mem,verdict_by_cuts h terms n cuts ready]
    have veto := List.any_eq_true (l := cuts) (p := fun c => rejects (cutVerdict h terms n c))
    simp only [rejects_exact] at veto
    rw [← veto]
    cases cuts.any (fun c => rejects (cutVerdict h terms n c)) <;>
      cases firstGap h terms n cuts <;> simp

theorem agrees_with_review (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Cut K P))
    (checked : CourtCappedHistory.review h terms cuts = .ok range)
    (individual : candidates h terms cuts = .ok results) (n : Nat) :
    (n,Verdict.confirmed) ∈ results.outcomes ↔ ∃ r, range = some r ∧ r.admits (some n) :=
  (candidates_exact h terms cuts individual n).trans (review_exact h terms cuts checked n).symm

section Examples
open CourtAwardHistory.Examples

private def minimum (reading : Penalty.MinimumUnitReading) : Hearing String String :=
  let a := hearing.assessment
  {hearing with assessment := {a with reading, history := {a.history with accrued := ⟨.contract,1⟩,floor := 0}}}

example : candidates (minimum .bookGap) terms [] = .ok ⟨.openMinimum,[]⟩ ∧
    candidates (minimum .keepMinimum) terms [] = .ok ⟨.interval 1 1,[(1,.confirmed)]⟩ := ⟨rfl,rfl⟩

private def pendingCut (cap : Nat) : Cut String String :=
  ⟨beforeDecision.cut,beforeDecision.knownThrough,
    {beforeDecision.ledger.file with limit := .inAdvance cap .pending},20⟩

private def later (award total : Nat) : Cut String String :=
  let s := afterDecision award total
  ⟨s.cut,s.knownThrough,s.ledger.file,total⟩

example : firstGap hearing terms 12 [pendingCut 19,pendingCut 4] =
    some (pendingCut 4,.intentEvidence) ∧
    firstGap hearing terms 16 [pendingCut 19,pendingCut 4] = none := ⟨rfl,rfl⟩

private def groups (cuts : List (Cut String String)) (status : Verdict String) := do
  let results ← candidates hearing terms cuts
  return (results.outcomes.filter (fun (pair : Nat × Verdict String) => decide (pair.2 = status))).map Prod.fst

example : groups [pendingCut 19] .confirmed = .ok [12,13,14,15,16,17,18,19,20] ∧
    groups [pendingCut 4] .confirmed = .ok [16,17,18,19,20] ∧
    groups [pendingCut 4] (.pending .intentEvidence) = .ok [12,13,14,15] ∧
    groups [pendingCut 4,later 16 16] .confirmed = .ok [16] ∧
    groups [pendingCut 4,later 16 16] (.pending .intentEvidence) = .ok [] ∧
    groups [pendingCut 4,later 41 37] .confirmed = .error .penaltyEvidence := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Obligations.Audit.CourtAwardCandidates
