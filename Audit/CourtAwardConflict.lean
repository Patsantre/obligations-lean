import Audit.CourtAwardHistory

namespace Obligations.Audit.CourtAwardConflict
open CourtAwardHistory CourtAwardRange CourtOffsetConsistency

/-- При открытом вопросе об одной копейке числового присуждения нет. -/
def possible (base : Awards) (rows : List TotalObservation) : Bool :=
  match matchingTotals base rows with
  | some (.interval lo hi) => decide (lo ≤ hi)
  | _ => false

theorem possible_exact (base : Awards) (rows : List TotalObservation) :
    possible base rows = true ↔ ∃ n, base.admits (some n) ∧ ∀ row ∈ rows, row.accepts n := by
  have eq (n : Nat) := matchingTotals_exact base rows n
  cases result : matchingTotals base rows with
  | none => simp only [possible,result,Bool.false_eq_true,false_iff]; rintro ⟨n,h,all⟩; have := (eq n).mpr ⟨h,all⟩; simp [result] at this
  | some range =>
    cases range with
    | openMinimum =>
      simp only [possible,result,Bool.false_eq_true,false_iff]; rintro ⟨n,h,all⟩; have := (eq n).mpr ⟨h,all⟩; simp [result,Awards.admits] at this
    | interval lo hi =>
      simp only [possible,result,decide_eq_true_eq]
      constructor
      · intro sorted
        exact ⟨lo,(eq lo).mp ⟨_,result,Nat.le_refl _,sorted⟩⟩
      · rintro ⟨n,h,all⟩
        obtain ⟨r,found,inside⟩ := (eq n).mpr ⟨h,all⟩
        rw [result] at found
        cases found
        exact Nat.le_trans inside.1 inside.2

private def lower (base : Awards) (row : TotalObservation) :=
  match matchingTotals base [row] with
  | some (.interval lo _) => lo
  | _ => 0

private theorem closeDown (base : Awards) (row : TotalObservation) (n : Nat)
    (start : base.admits (some n)) (fits : row.accepts n) :
    lower base row ≤ n ∧ ∀ k, lower base row ≤ k → k ≤ n → base.admits (some k) ∧ row.accepts k := by
  have eq (v : Nat) := matchingTotals_exact base [row] v
  obtain ⟨r,found,inside⟩ := (eq n).mpr ⟨start,by simpa using fits⟩
  cases r with
  | openMinimum => contradiction
  | interval lo hi =>
    change lo ≤ n ∧ n ≤ hi at inside
    simp only [lower,found]
    refine ⟨inside.1,fun k h low => ?_⟩
    simpa using (eq k).mp ⟨_,found,h,Nat.le_trans low inside.2⟩

private def highest (score : A → Nat) (first : A) : List A → A
  | [] => first
  | row :: rest =>
    let winner := highest score first rest
    if score winner < score row then row else winner

private theorem highest_spec (score : A → Nat) (first : A) (rest : List A) :
    let winner := highest score first rest
    winner ∈ first :: rest ∧ ∀ row ∈ first :: rest, score row ≤ score winner := by
  induction rest with
  | nil => simp [highest,List.mem_cons]
  | cons row rest ih =>
    let old := highest score first rest
    obtain ⟨mem,bound⟩ := ih
    have oldMem : old ∈ first :: row :: rest := by
      rcases List.mem_cons.mp mem with eq | tail
      · exact eq ▸ .head _
      · exact .tail _ (.tail _ tail)
    simp only [highest]
    split <;> rename_i cmp
    · refine ⟨.tail _ (.head _),?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rem
      · exact Nat.le_trans (bound _ (.head _)) (Nat.le_of_lt cmp)
      · rcases List.mem_cons.mp rem with rfl | tail
        · exact Nat.le_refl _
        · exact Nat.le_trans (bound _ (.tail _ tail)) (Nat.le_of_lt cmp)
    · refine ⟨oldMem,?_⟩
      intro v member
      rcases List.mem_cons.mp member with rfl | rem
      · exact bound _ (.head _)
      · rcases List.mem_cons.mp rem with rfl | tail
        · exact Nat.le_of_not_lt cmp
        · exact bound _ (.tail _ tail)

private theorem pivot_exact (base : Awards) (row : A → TotalObservation) (keys : List A) (pick : A)
    (member : pick ∈ keys) (largest : ∀ k ∈ keys, lower base (row k) ≤ lower base (row pick)) :
    possible base (keys.map row) = true ↔ ∀ k ∈ keys, possible base [row pick,row k] = true := by
  constructor
  · intro live k hk
    obtain ⟨n,start,all⟩ := (possible_exact ..).mp live
    have one := all _ (List.mem_map_of_mem row member)
    have two := all _ (List.mem_map_of_mem row hk)
    exact (possible_exact ..).mpr ⟨n,start,by simp [one,two]⟩
  · intro pairs
    have each (k : A) (hk : k ∈ keys) :
        base.admits (some (lower base (row pick))) ∧ (row k).accepts (lower base (row pick)) := by
      obtain ⟨n,h,both⟩ := (possible_exact ..).mp (pairs k hk)
      have lo := (closeDown base _ n h (both _ (.head _))).1
      exact (closeDown base _ n h (both _ (.tail _ (.head _)))).2 _ (largest k hk) lo
    refine (possible_exact ..).mpr ⟨_,(each pick member).1,?_⟩
    intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    exact (each k hk).2

theorem pairwise_exact (base : Awards) (first : TotalObservation) (rest : List TotalObservation) :
    possible base (first :: rest) = true ↔
      ∀ p ∈ first :: rest, ∀ q ∈ first :: rest, possible base [p,q] = true := by
  constructor
  · intro live p hp q hq
    obtain ⟨n,h,all⟩ := (possible_exact ..).mp live
    exact (possible_exact ..).mpr ⟨n,h,by simp [all p hp,all q hq]⟩
  · intro pairs
    let pick := highest (lower base) first rest
    obtain ⟨mem,bound⟩ := highest_spec (lower base) first rest
    simpa using (pivot_exact base id (first :: rest) pick mem bound).mpr (pairs pick mem)

private theorem find_spec (p : A → Bool) (xs : List A) :
    match xs.find? p with
    | none => ∀ x ∈ xs, p x = false
    | some x => x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [List.find?]
  | cons x xs ih =>
    cases h : p x with
    | true => simp [List.find?,h,List.mem_cons]
    | false =>
      simp only [List.find?,h]
      cases found : xs.find? p <;> rw [found] at ih
      · intro k mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact h
        · exact ih k tail
      · exact ⟨.tail _ ih.1,ih.2⟩

inductive Conflict (A : Type) where
  | noNumericAward
  | single (key : A)
  | pair (first second : A)
  deriving DecidableEq

def diagnose (base : Awards) (row : A → TotalObservation) (keys : List A) : Option (Conflict A) :=
  if !possible base [] then some .noNumericAward else
  match keys with
  | [] => none
  | first :: rest =>
    let all := first :: rest
    match all.find? (fun k => !possible base [row k]) with
    | some k => some (.single k)
    | none =>
      let pick := highest (fun k => lower base (row k)) first rest
      (all.find? (fun k => !possible base [row pick,row k])).map (.pair pick)

theorem diagnose_spec (base : Awards) (row : A → TotalObservation) (keys : List A) :
    match diagnose base row keys with
    | none => possible base (keys.map row) = true
    | some .noNumericAward => possible base [] = false
    | some (.single k) => possible base [] = true ∧ k ∈ keys ∧ possible base [row k] = false
    | some (.pair p q) => p ∈ keys ∧ q ∈ keys ∧ possible base [row p,row q] = false ∧
        ∀ k ∈ keys, possible base [row k] = true := by
  unfold diagnose
  cases start : possible base [] with
  | false => simp
  | true =>
    cases keys with
    | nil => exact start
    | cons first rest =>
      let keys := first :: rest
      let pick := highest (fun k => lower base (row k)) first rest
      obtain ⟨mem,bound⟩ := highest_spec (fun k => lower base (row k)) first rest
      have singles := find_spec (fun k => !possible base [row k]) keys
      cases one : keys.find? (fun k => !possible base [row k]) with
      | some k =>
        rw [one] at singles
        dsimp only [keys] at one
        simp only [one,Bool.not_true,Bool.false_eq_true,if_false]
        exact ⟨trivial,singles.1,by simpa using singles.2⟩
      | none =>
        rw [one] at singles
        dsimp only
        dsimp only [keys] at one
        rw [one]
        have pairs := find_spec (fun k => !possible base [row pick,row k]) keys
        cases two : keys.find? (fun k => !possible base [row pick,row k]) with
        | none =>
          rw [two] at pairs
          exact (pivot_exact base row keys pick mem bound).mpr (fun k hk => by simpa using pairs k hk)
        | some q =>
          rw [two] at pairs
          exact ⟨mem,pairs.1,by simpa using pairs.2,fun k hk => by simpa using singles k hk⟩

variable [DecidableEq K] [DecidableEq P]

private theorem labeled_exact (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Snapshot K P))
    (read : readSnapshots h terms cuts = .ok rows) :
    (cuts.zip rows).map Prod.fst = cuts ∧ (cuts.zip rows).map Prod.snd = rows ∧ ∀ k ∈ cuts.zip rows, k.1 ∈ cuts ∧
      observeTotal (k.1.hearing h) terms k.1.ledger k.1.total = .ok k.2 := by
  induction cuts generalizing rows with
  | nil => cases read; simp
  | cons s rest ih =>
    cases first : observeTotal (s.hearing h) terms s.ledger s.total with
    | error err => simp [readSnapshots,first,bind,Except.bind] at read
    | ok row =>
      cases tail : readSnapshots h terms rest with
      | error err => simp [readSnapshots,first,tail,bind,Except.bind] at read
      | ok other =>
        simp [readSnapshots,first,tail,bind,Except.bind,pure,Except.pure] at read
        subst rows
        obtain ⟨keys,all,each⟩ := ih tail
        change s :: (rest.zip other).map Prod.fst = s :: rest ∧ row :: (rest.zip other).map Prod.snd = row :: other ∧
          ∀ k ∈ (s,row) :: rest.zip other, _
        refine ⟨congrArg (s :: ·) keys,congrArg (row :: ·) all,?_⟩
        intro k member
        rcases List.mem_cons.mp member with rfl | m
        · exact ⟨.head _,first⟩
        · exact ⟨.tail _ (each k m).1,(each k m).2⟩

def diagnoseDates (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Snapshot K P)) :=
  (readSnapshots h terms cuts).map fun rows =>
    diagnose (awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading)
      Prod.snd (cuts.zip rows)

/-- У каждой указанной даты проверяется предметное объяснение остатка,
включая уже известное решение. Для пары каждую отдельную дату можно объяснить. -/
theorem dates_spec (h : Hearing K P) (terms : TariffFile K P) (cuts : List (Snapshot K P))
    (done : diagnoseDates h terms cuts = .ok result) :
    let base := awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading
    match result with
    | none => ∃ n, base.admits (some n) ∧ ∀ s ∈ cuts, s.explains h terms n
    | some .noNumericAward => ¬ ∃ n, base.admits (some n)
    | some (.single key) => key.1 ∈ cuts ∧ (∃ n, base.admits (some n)) ∧
        ¬ ∃ n, base.admits (some n) ∧ key.1.explains h terms n
    | some (.pair k j) => k.1 ∈ cuts ∧ j.1 ∈ cuts ∧
        (¬ ∃ n, base.admits (some n) ∧ k.1.explains h terms n ∧ j.1.explains h terms n) ∧
        ∀ s ∈ cuts, ∃ n, base.admits (some n) ∧ s.explains h terms n := by
  let base := awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading
  cases checked : readSnapshots h terms cuts with
  | error err => simp [diagnoseDates,checked,Except.map] at done
  | ok rows =>
    simp [diagnoseDates,checked,Except.map] at done
    have spec := diagnose_spec base Prod.snd (cuts.zip rows)
    change diagnose base Prod.snd (cuts.zip rows) = result at done
    rw [done] at spec
    obtain ⟨keys,all,linked⟩ := labeled_exact h terms cuts checked
    have same (k) (mem : k ∈ cuts.zip rows) (n) : k.2.accepts n ↔ k.1.explains h terms n := by
      obtain ⟨_,row⟩ := linked k mem
      exact observation_exact _ _ _ row n
    have whole (n) : (∀ r ∈ rows, r.accepts n) ↔ ∀ s ∈ cuts, s.explains h terms n := by
      constructor
      · intro accepts s hs
        obtain ⟨k,mem,eq⟩ := List.mem_map.mp (show s ∈ (cuts.zip rows).map Prod.fst by rw [keys]; exact hs)
        have inRows : k.2 ∈ rows := all ▸ List.mem_map_of_mem Prod.snd mem
        exact eq ▸ (same k mem n).mp (accepts _ inRows)
      · intro explains r hr
        obtain ⟨k,mem,eq⟩ := List.mem_map.mp (show r ∈ (cuts.zip rows).map Prod.snd by rw [all]; exact hr)
        exact eq ▸ (same k mem n).mpr (explains _ (linked k mem).1)
    cases result with
    | none =>
      rw [all] at spec
      obtain ⟨n,start,each⟩ := (possible_exact ..).mp spec
      exact ⟨n,start,(whole n).mp each⟩
    | some conflict =>
      cases conflict with
      | noNumericAward =>
        change ¬ ∃ n, base.admits (some n)
        change possible base [] = false at spec
        rintro ⟨n,ok⟩
        have live := (possible_exact base []).mpr ⟨n,ok,by simp⟩
        simp [live] at spec
      | single k =>
        obtain ⟨live,mem,dead⟩ := spec
        obtain ⟨n,ok,_⟩ := (possible_exact ..).mp live
        refine ⟨(linked k mem).1,⟨n,ok⟩,?_⟩
        rintro ⟨v,start,explains⟩
        have good := (same k mem v).mpr explains
        have pass := (possible_exact base [k.2]).mpr ⟨v,start,by simpa using good⟩
        simp [pass] at dead
      | pair k j =>
        obtain ⟨mk,mj,dead,singles⟩ := spec
        refine ⟨(linked k mk).1,(linked j mj).1,?_,?_⟩
        · rintro ⟨n,start,one,two⟩
          have p := (same k mk n).mpr one
          have q := (same j mj n).mpr two
          have pass := (possible_exact base [k.2,j.2]).mpr ⟨n,start,by simp [p,q]⟩
          simp [pass] at dead
        · intro s ms
          obtain ⟨key,mem,eq⟩ := List.mem_map.mp (show s ∈ (cuts.zip rows).map Prod.fst from by
            rw [keys]; exact ms)
          obtain ⟨n,start,good⟩ := (possible_exact ..).mp (singles key mem)
          exact ⟨n,start,eq ▸ (same key mem n).mp (good _ (.head _))⟩

section Examples
open CourtAwardHistory.Examples

private def days (cuts : List (Snapshot String String)) :=
  (diagnoseDates hearing terms cuts).map (Option.map (fun
    | .noNumericAward => Conflict.noNumericAward
    | .single k => .single k.1.cut.day
    | .pair k j => .pair k.1.cut.day j.1.cut.day))

example : days [beforeDecision,afterDecision 16 16] = .ok none ∧
    days [beforeDecision,afterDecision 30 26] = .ok (some (.pair 4 2)) ∧
    days [beforeDecision,afterDecision 30 25] = .ok (some (.single 4)) ∧
    days [beforeDecision,afterDecision 41 37] = .error .penaltyEvidence ∧
    diagnose .openMinimum (fun _ : Unit => TotalObservation.mk .openMinimum 0 0 0) [] =
      some .noNumericAward := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Examples
end Obligations.Audit.CourtAwardConflict
