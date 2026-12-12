import Audit.ElectionDeclaration

namespace Obligations.Audit.ChoiceCalendarOrder
open Consistency ChoiceOfPerformance ChoiceTiming PerformanceTerm ChoiceConsistency

variable (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
variable (limit : Deadline a.holder) (cal : Calendar) (formed cut : Nat)

private def step (prior : Option (Election a)) (event : Event P) : Option (Election a) :=
  earlier prior (event.election a limit cal formed cut)

def recorded (events : List (Event P)) (e : Election a) :=
  ∃ event ∈ events, event.election a limit cal formed cut = some e

def earliest (events : List (Event P)) (e : Election a) :=
  recorded a limit cal formed cut events e ∧
    ∀ q, recorded a limit cal formed cut events q → e.day ≤ q.day

private theorem fold_spec (events : List (Event P)) (prior : Option (Election a)) :
    let possible := fun e => prior = some e ∨ recorded a limit cal formed cut events e
    match events.foldl (step a limit cal formed cut) prior with
    | none => ∀ e, ¬ possible e
    | some e => possible e ∧ ∀ q, possible q → e.day ≤ q.day := by
  induction events generalizing prior with
  | nil =>
    cases prior <;> simp [recorded]
  | cons event rest ih =>
    simp only [List.foldl_cons]
    let next := step a limit cal formed cut prior event
    have sound := ih next
    let old := fun (e : Election a) => prior = some e ∨ event.election a limit cal formed cut = some e
    have lift (e : Election a) (h : next = some e) : old e := by
      dsimp [next, step] at h
      dsimp [old]
      cases prior <;> cases he : event.election a limit cal formed cut <;> simp_all [earlier]
      split at h <;> simp_all
    have bounded (e : Election a) (h : old e) : ∃ q, next = some q ∧ q.day ≤ e.day := by
      dsimp [next,step]
      dsimp [old] at h
      cases prior <;> cases he : event.election a limit cal formed cut <;> simp_all [earlier]
      split <;> simp_all <;> rcases h with rfl | rfl <;> omega
    have mem (e : Election a) :
        (prior = some e ∨ recorded a limit cal formed cut (event :: rest) e) ↔
          old e ∨ recorded a limit cal formed cut rest e := by
      simp [old,recorded,List.mem_cons,or_and_right,exists_or,or_assoc]
    generalize hn : step a limit cal formed cut prior event = acc
    have heq : acc = next := hn.symm
    subst acc
    cases hr : rest.foldl (step a limit cal formed cut) next with
    | none =>
      rw [hr] at sound
      intro e h
      rcases (mem e).mp h with yes | tail
      · obtain ⟨q,hq,_⟩ := bounded e yes
        exact sound q (Or.inl hq)
      · exact sound e (Or.inr tail)
    | some e =>
      rw [hr] at sound
      obtain ⟨existsRow,first⟩ := sound
      refine ⟨(mem e).mpr (existsRow.elim (fun h => Or.inl (lift e h)) Or.inr),fun q h => ?_⟩
      rcases (mem q).mp h with yes | tail
      · obtain ⟨r,hr,le⟩ := bounded q yes
        exact Nat.le_trans (first r (Or.inl hr)) le
      · exact first q (Or.inr tail)

theorem no_election_iff (events : List (Event P)) :
    electionAsOf a limit cal formed cut events = none ↔
      ∀ e, ¬ recorded a limit cal formed cut events e := by
  have spec := fold_spec a limit cal formed cut events none
  change (events.foldl (step a limit cal formed cut) none = none) ↔ _
  cases h : events.foldl (step a limit cal formed cut) none with
  | none => simpa [h] using spec
  | some e =>
    simp [h] at spec
    constructor
    · intro impossible; cases impossible
    · intro empty; exact (empty e spec.1).elim

theorem chosen_first (events : List (Event P)) (e : Election a)
    (chosen : electionAsOf a limit cal formed cut events = some e) :
    earliest a limit cal formed cut events e := by
  have spec := fold_spec a limit cal formed cut events none
  change events.foldl (step a limit cal formed cut) none = some e at chosen
  simpa [chosen,earliest] using spec

/-- An eligible entry on the earliest day remains selected when it is
listed first, including in the presence of other entries on the same day. -/
theorem first_among_ties (v : Event P) (rest : List (Event P)) (e : Election a)
    (entry : v.election a limit cal formed cut = some e)
    (minimal : ∀ q, recorded a limit cal formed cut rest q → e.day ≤ q.day) :
    electionAsOf a limit cal formed cut (v :: rest) = some e := by
  unfold electionAsOf
  simp only [List.foldl_cons, entry]
  change rest.foldl _ (some e) = some e
  induction rest with
  | nil => rfl
  | cons w tail ih =>
    have bound (q : Election a) (hq : w.election a limit cal formed cut = some q) :=
      minimal q ⟨w, List.mem_cons_self _ _, hq⟩
    have stay : earlier (some e) (w.election a limit cal formed cut) = some e := by
      cases h : w.election a limit cal formed cut with
      | none => rfl
      | some q => simp [earlier, Nat.not_lt_of_ge (bound q h)]
    simp only [List.foldl_cons, stay]
    apply ih
    intro q hq
    obtain ⟨u, member, hu⟩ := hq
    exact minimal q ⟨u, List.mem_cons_of_mem _ member, hu⟩

private theorem split_member {v : α} {xs : List α} (member : v ∈ xs) :
    ∃ left right, xs = left ++ v :: right := by
  induction xs with
  | nil => cases member
  | cons w tail ih =>
    cases member with
    | head => exact ⟨[],tail,rfl⟩
    | tail _ h =>
      obtain ⟨left,right,rfl⟩ := ih h
      exact ⟨w :: left,right,rfl⟩

private theorem move_member (x v : α) (left right : List α) :
    x ∈ left ++ v :: right ↔ x ∈ v :: (left ++ right) := by
  induction left with
  | nil => exact Iff.rfl
  | cons w tail ih =>
    simp only [List.cons_append,List.mem_cons] at ih ⊢
    rw [ih,or_left_comm]

/-- Moving a single recorded event to the front suffices to realize every
possible earliest election, without duplicating or discarding entries. -/
theorem earliest_iff_replay (events : List (Event P)) (e : Election a) :
    earliest a limit cal formed cut events e ↔
      ∃ left v right, events = left ++ v :: right ∧
        electionAsOf a limit cal formed cut (v :: (left ++ right)) = some e := by
  constructor
  · rintro ⟨⟨v,hv,entry⟩,minimal⟩
    obtain ⟨left,right,rfl⟩ := split_member hv
    refine ⟨left,v,right,rfl,first_among_ties _ _ _ _ _ _ _ _ entry ?_⟩
    rintro q ⟨x,hx,row⟩
    exact minimal q ⟨x,(move_member ..).mpr (List.mem_cons_of_mem _ hx),row⟩
  · rintro ⟨left,v,right,rfl,chosen⟩
    obtain ⟨⟨x,hx,row⟩,minimal⟩ := chosen_first _ _ _ _ _ _ _ chosen
    refine ⟨⟨x,(move_member ..).mpr hx,row⟩,?_⟩
    rintro q ⟨y,hy,other⟩
    exact minimal q ⟨y,(move_member ..).mp hy,other⟩

/-- Each effective event, including an initiative after the deadline, has
exactly its selected performance as outcome in the registered declaration model. -/
theorem declaration_exact (e : Election a) (cutAt known : Surety.Moment) (o : Option P) :
    Composition.Witness (alternative P) (ElectionDeclaration.assessment a e.priorStage
      e.initiative e.selected cutAt known) o ↔ o = some e.selected := by
  obtain ⟨p,day,stage,actor,fixes⟩ := e
  constructor
  · intro w
    exact w.2 true () (some p) ⟨fixes,rfl⟩
  · rintro rfl
    refine ⟨Or.inl ⟨?_,rfl⟩,?_⟩
    · cases fixes with
      | inTime allowed => exact ⟨allowed,rfl⟩
      | afterDeadline allowed => exact ⟨allowed,rfl⟩
    · intro source _ result claim
      cases source with
      | false => exact (claim.1 fixes).elim
      | true => exact claim.2.symm

/-- Exact range of declaration outcomes when the sequence within a day
is unknown. The two sides use the same event list and agreement. -/
theorem possible_performance (events : List (Event P)) (cutAt known : Surety.Moment) (p : P) :
    (∃ left v right, ∃ e : Election a, events = left ++ v :: right ∧
      electionAsOf a limit cal formed cut (v :: (left ++ right)) = some e ∧
      Composition.Witness (alternative P) (ElectionDeclaration.assessment a e.priorStage
        e.initiative e.selected cutAt known) (some p)) ↔
    ∃ e, earliest a limit cal formed cut events e ∧ e.selected = p := by
  constructor
  · rintro ⟨left,v,right,e,split,chosen,w⟩
    exact ⟨e,(earliest_iff_replay ..).mpr ⟨left,v,right,split,chosen⟩,
      (Option.some.inj ((declaration_exact ..).mp w)).symm⟩
  · rintro ⟨e,h,rfl⟩
    obtain ⟨left,v,right,split,chosen⟩ := (earliest_iff_replay ..).mp h
    exact ⟨left,v,right,e,split,chosen,(declaration_exact ..).mpr rfl⟩

end Obligations.Audit.ChoiceCalendarOrder
