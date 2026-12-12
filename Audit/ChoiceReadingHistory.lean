import Audit.ChoiceLossDamages

namespace Obligations.Audit.ChoiceReadingHistory
open ChoiceLossBook ChoiceLossDamages ChoiceOrderFields Consistency

def extendPosition (c : Case P) : Position → Position
  | .outside x => .outside (supplement c x)
  | other => other

theorem dated_readings [DecidableEq P] (h : Hearing P) (o : h.Order) (cut : Surety.Moment)
    (side : Bool) (file : Damages.File String P) :
    atDate {h with reading := .plenum54} o cut side file =
      extendPosition h.caseFile (atDate {h with reading := .fixedSubjectOnly} o cut side file) := by
  unfold atDate ChoiceLossDamages.read
  dsimp only
  rw [readings_related]
  cases cut.before h.caseFile.loss.when || h.seen.before cut with
  | true => rfl
  | false =>
    cases raw : ChoiceLossBook.read h.caseFile (h.prior ++ ChoiceLossOrder.earlierEvents h.left h.right o)
        h.seen .fixedSubjectOnly with
    | error err => rfl
    | ok x =>
      cases x with
      | openBeforeChoice =>
        cases out : ChoiceConsequences.beforeChoice
            (h.caseFile.deadline.holderOn h.caseFile.calendar h.caseFile.loss.when.day) h.caseFile.cause <;>
          simp [supplement,out,Option.elim,Except.map,pure,Except.pure,bind,Except.bind,extendPosition]
      | beforeChoice => rfl
      | otherSubject => rfl
      | affected =>
        simp only [supplement,Except.map,bind,Except.bind,Bool.false_eq_true,if_false,pure,Except.pure]
        cases h.caseFile.loss.apply (h.caseFile.book false) cut h.seen with
        | error err => rfl
        | ok r =>
          cases qty : r.inKind <;> cases award : r.lossAward side file (fun _ n => n) <;>
            simp [qty,award,extendPosition]

/-- Пара состоит из одной трактовки для всего дела и одного порядка
событий. Первой проверяется основная трактовка. -/
def candidates [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P) :
    List (Reading × h.Order) :=
  [Reading.fixedSubjectOnly,.plenum54].bind fun reading =>
    (matchingOrders {h with reading} a b obs side file).map (fun order => (reading,order))

theorem candidates_exact [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P)
    (reading : Reading) (o : h.Order) :
    (reading,o) ∈ candidates h a b obs side file ↔ ChoiceLossOrder.Admissible (a ++ b) o ∧
      ∀ item ∈ obs, atDate {h with reading} o item.1 side file = item.2 := by
  rw [← matching_exact {h with reading} a b obs side file o]
  constructor
  · intro mem
    obtain ⟨_,_,rows⟩ := (Composition.member_bind ..).mp mem
    obtain ⟨_,ok,eq⟩ := List.mem_map.mp rows
    cases eq
    exact ok
  · intro mem
    exact (Composition.member_bind ..).mpr ⟨reading,by cases reading <;> simp [List.mem_cons],
      List.mem_map.mpr ⟨o,mem,rfl⟩⟩

theorem later_for_same_order [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P) (o : h.Order)
    (main : (.fixedSubjectOnly,o) ∈ candidates h a b obs side file) :
    (.plenum54,o) ∈ candidates h a b obs side file ↔
      ∀ item ∈ obs, extendPosition h.caseFile item.2 = item.2 := by
  obtain ⟨admit,known⟩ := (candidates_exact ..).mp main
  rw [candidates_exact]
  constructor
  · rintro ⟨_,all⟩ item mem
    simpa only [dated_readings,known item mem] using all item mem
  · intro fixed
    exact ⟨admit,fun item mem => by rw [dated_readings,known item mem,fixed item mem]⟩

def allCandidates (h : Hearing P) : List (Reading × h.Order) :=
  [Reading.fixedSubjectOnly,.plenum54].bind fun reading =>
    (ChoiceLossOrder.orders ([] : h.Constraints)).map (fun order => (reading,order))

private theorem universe_exact (h : Hearing P) (reading : Reading) (o : h.Order) :
    (reading,o) ∈ allCandidates h ↔ o ∈ ChoiceLossOrder.orders ([] : h.Constraints) := by
  constructor
  · intro mem
    obtain ⟨_,_,rows⟩ := (Composition.member_bind ..).mp mem
    obtain ⟨_,found,eq⟩ := List.mem_map.mp rows
    cases eq
    exact found
  · intro mem
    exact (Composition.member_bind ..).mpr ⟨reading,by cases reading <;> simp [List.mem_cons],
      List.mem_map.mpr ⟨o,mem,rfl⟩⟩

def check [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (file : Damages.File String P) (ban : PublicAct.Ban P) (acts : List (Surety.Moment × ActPosition))
    (candidate : Reading × h.Order) :=
  let hearing := {h with reading := candidate.1}
  withAct hearing ban acts candidate.2 (chronologyCheck hearing a b subjects obs side file candidate.2)

theorem registry_exact [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (file : Damages.File String P) (ban : PublicAct.Ban P) (acts : List (Surety.Moment × ActPosition))
    (reading : Reading) (o : h.Order) :
    (reading,o) ∈ ParagraphReview.remaining (allCandidates h) (check h a b subjects obs side file ban acts) ↔
      (reading,o) ∈ candidates h a b obs side file ∧
      (∀ subject ∈ subjects, h.selected o = subject) ∧ ∀ item ∈ acts, actAt h o ban item.1 = item.2 := by
  let view := {h with reading}
  rw [ParagraphReview.remaining_exact,universe_exact]
  change (o ∈ ChoiceLossOrder.orders [] ∧ ∀ p,
    withAct view ban acts o (chronologyCheck view a b subjects obs side file o) p ≠ some false) ↔ _
  rw [← ParagraphReview.remaining_exact (ChoiceLossOrder.orders ([] : h.Constraints)) (fun k => withAct view ban acts k (chronologyCheck view a b subjects obs side file k)) o,withAct_remaining view ban acts _ _ (fun _ => rfl),
    chronology_remaining view a b subjects obs side file o,matching_exact view a b obs side file o,candidates_exact h a b obs side file reading o]
  change ((_ ∧ _) ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _ ∧ _
  exact and_assoc

def conflicts [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (file : Damages.File String P) (ban : PublicAct.Ban P) (acts : List (Surety.Moment × ActPosition)) :=
  ParagraphConflict.core (allCandidates h) (check h a b subjects obs side file ban acts)

theorem conflicts_none [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (file : Damages.File String P) (ban : PublicAct.Ban P) (acts : List (Surety.Moment × ActPosition)) :
    conflicts h a b subjects obs side file ban acts = none ↔
      ∃ reading o, (reading,o) ∈ candidates h a b obs side file ∧
      (∀ subject ∈ subjects, h.selected o = subject) ∧ ∀ item ∈ acts, actAt h o ban item.1 = item.2 := by
  unfold conflicts
  rw [ParagraphConflict.core_none]
  constructor
  · rintro ⟨⟨reading,o⟩,mem⟩
    exact ⟨reading,o,(registry_exact ..).mp mem⟩
  · rintro ⟨reading,o,mem⟩
    exact ⟨(reading,o),(registry_exact ..).mpr mem⟩

/-- Среди дат совместимой дополнительной трактовки указываем именно те
наблюдения, для которых на той же хронологии понадобилось дополнение. -/
def supplementedObservations [DecidableEq P] (h : Hearing P) (o : h.Order)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P) :=
  obs.filter fun item => atDate {h with reading := .fixedSubjectOnly} o item.1 side file != item.2

theorem supplemented_exact [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (obs : List (Surety.Moment × Position)) (side : Bool) (file : Damages.File String P)
    (o : h.Order) (later : (.plenum54,o) ∈ candidates h a b obs side file)
    (item : Surety.Moment × Position) :
    item ∈ supplementedObservations h o obs side file ↔ item ∈ obs ∧
      atDate {h with reading := .fixedSubjectOnly} o item.1 side file = .outside .openBeforeChoice ∧
      item.2 ≠ .outside .openBeforeChoice := by
  have observed := ((candidates_exact ..).mp later).2
  simp only [supplementedObservations,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨mem,diff⟩
    have result := observed item mem
    rw [dated_readings] at result
    generalize atDate {h with reading := .fixedSubjectOnly} o item.1 side file = base at result diff ⊢
    have gap : base = .outside .openBeforeChoice := by
      cases base with
      | outside reason => cases reason <;> first | rfl | exact False.elim (diff result)
      | _ => exact False.elim (diff result)
    exact ⟨mem,gap,fun eq => diff (gap.trans eq.symm)⟩
  · rintro ⟨mem,base,diff⟩
    exact ⟨mem,fun eq => diff (eq.symm.trans base)⟩

theorem main_registry_iff_no_supplement [DecidableEq P] (h : Hearing P) (a b : h.Constraints)
    (subjects : List (Option Bool)) (obs : List (Surety.Moment × Position)) (side : Bool)
    (file : Damages.File String P) (ban : PublicAct.Ban P) (acts : List (Surety.Moment × ActPosition))
    (o : h.Order) (later : (.plenum54,o) ∈ ParagraphReview.remaining (allCandidates h)
      (check h a b subjects obs side file ban acts)) :
    (.fixedSubjectOnly,o) ∈ ParagraphReview.remaining (allCandidates h)
      (check h a b subjects obs side file ban acts) ↔ supplementedObservations h o obs side file = [] := by
  obtain ⟨candidate,rest⟩ := (registry_exact ..).mp later
  have admissible := ((candidates_exact ..).mp candidate).1
  rw [registry_exact,candidates_exact]
  constructor
  · rintro ⟨⟨_,all⟩,_⟩
    cases eq : supplementedObservations h o obs side file with
    | nil => rfl
    | cons x xs =>
      have mem : x ∈ supplementedObservations h o obs side file := eq ▸ List.Mem.head _
      obtain ⟨belongs,gap,diff⟩ := (supplemented_exact h a b obs side file o candidate x).mp mem
      exact False.elim (diff ((all x belongs).symm.trans gap))
  · intro empty
    refine ⟨⟨admissible,fun x mem => ?_⟩,rest⟩
    apply Classical.byContradiction
    intro diff
    have bad : x ∈ supplementedObservations h o obs side file :=
      List.mem_filter.mpr ⟨mem,by simpa using diff⟩
    rw [empty] at bad
    contradiction

private def hearing : Hearing String := ⟨paintingCase,[],[],[],⟨30,0⟩,.fixedSubjectOnly⟩
private def file : Damages.File String String :=
  {ref := refFor paintingCase.loss true,market := {place := "Москва",currency := "рубль"},
   completeThrough := ⟨30,0⟩,heads := []}

private def openAt (day : Nat) : Surety.Moment × Position := (⟨day,0⟩,.outside .openBeforeChoice)
private def supplementedAt (day : Nat) : Surety.Moment × Position :=
  (⟨day,0⟩,.outside (.beforeChoice .remainingPerformance))

private def review (obs : List (Surety.Moment × Position)) := candidates hearing [] [] obs true file

example : review [openAt 17,openAt 20] = [(.fixedSubjectOnly,[none])] := rfl
example : review [supplementedAt 17,supplementedAt 20] = [(.plenum54,[none])] := rfl
example : review [openAt 17,supplementedAt 20] = [] := rfl
example : review [(⟨14,0⟩,.issue .chronology)] =
    [(.fixedSubjectOnly,[none]),(.plenum54,[none])] := rfl

private def ban : PublicAct.Ban String :=
  let yes := ClaimTransfer.Statutory.Evidence.decided true ⟨1,0⟩
  let no := ClaimTransfer.Statutory.Evidence.decided false ⟨1,0⟩
  {id := "запрет",issuer := ⟨.state,"орган","казна"⟩,target := paintingCase.loss.target,
   issued := ⟨12,0⟩,starts := paintingCase.loss.when,binding := yes,prevents := yes,
   legalAlternative := no,causedByDebtorWrong := no,agreementExcludesRevival := no,
   natureExcludesRevival := no}

example : conflicts hearing [] [] [] [openAt 17,supplementedAt 20] true file ban [] =
    some [⟨.liability,0⟩] := rfl
example : conflicts hearing [] [] [none] [supplementedAt 17] true file ban [(⟨20,0⟩,.choiceOpen)] =
    none := rfl

example : supplementedObservations hearing [none]
    [(⟨14,0⟩,.issue .chronology),supplementedAt 17,supplementedAt 20] true file =
    [supplementedAt 17,supplementedAt 20] := rfl

end Obligations.Audit.ChoiceReadingHistory
