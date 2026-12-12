import Audit.WireTransferParagraphs

namespace Obligations.Audit.SharedRateCalendar
open Consistency WireTransferParagraphs PaymentAllocation WireConsistency

abbrev Calendar := Nat → InterestForUse.Day

/-- Две ведомости могут относиться к разным договорам. Для сверки у каждой
своя исходная книга, сумма и комиссия. Календарь подставляется один на все. -/
structure Record (s : Sales K P I) (B L : Type) where
  wire : Assessment (History s B L) Reading
  terms : UseTerms
  fee : Nat
  proposal : DesignatedTransferParagraphs.Outcome

variable {s : Sales K P I} [DecidableEq K] [DecidableEq B]

def result (r : Record s B L) (calendar : Calendar) :=
  checkStatement r.wire {r.terms with calendar} r.fee r.proposal

theorem confirmed_iff (r : Record s B L) (calendar : Calendar) :
    result r calendar = .ok (some true) ↔
      ∃ day c, legalDay r.wire.history.wire r.wire.reading = some (some day) ∧ day ≤ r.wire.cut.day ∧
        UseInterestConsistency.close (useHistory r.wire {r.terms with calendar}) day = .ok c ∧
        r.proposal = DesignatedTransferParagraphs.statement (paymentCase (afterPeriod r.wire c) r.fee day).history := by
  constructor
  · intro ok
    unfold result checkStatement at ok
    split at ok
    · rename_i day date
      split at ok
      · cases ok
      · rename_i visible
        split at ok
        · rename_i c closed
          exact ⟨day,c,date,Nat.le_of_not_gt visible,closed,by simpa using ok⟩
        · split at ok <;> cases ok
        · cases ok
    · cases ok
  · rintro ⟨day,c,date,visible,closed,same⟩
    simp [result,checkStatement,date,Nat.not_lt_of_ge visible,closed,same]

theorem confirmed_amount (r : Record s B L) (calendar : Calendar) (day : Nat)
    (date : legalDay r.wire.history.wire r.wire.reading = some (some day))
    (ok : result r calendar = .ok (some true)) :
    UseInterestConsistency.accrued (useHistory r.wire {r.terms with calendar}) day =
      .ok (inferredAmount r.wire r.proposal) := by
  obtain ⟨t,c,d,_,closed,same⟩ := (confirmed_iff r calendar).mp ok
  rw [date] at d
  cases d
  obtain ⟨n,charged,entry⟩ := closed_statement _ _ r.fee _ closed
  rw [same,entry,infer_statement,charged]

/-- Набор альтернатив может включать неполные календари. Подтверждение
требует успешного расчёта каждой ведомости при одном и том же календаре. -/
def confirmedCalendars (rows : List (Record s B L)) (calendars : List Calendar) :=
  calendars.filter (fun cal => rows.all fun row => (result row cal).toOption == some (some true))

theorem common_calendar_exact (rows : List (Record s B L)) (calendars : List Calendar) (cal : Calendar) :
    cal ∈ confirmedCalendars rows calendars ↔ cal ∈ calendars ∧
      ∀ r ∈ rows, ∃ day c, legalDay r.wire.history.wire r.wire.reading = some (some day) ∧
        day ≤ r.wire.cut.day ∧ UseInterestConsistency.close (useHistory r.wire {r.terms with calendar := cal}) day = .ok c ∧
        r.proposal = DesignatedTransferParagraphs.statement (paymentCase (afterPeriod r.wire c) r.fee day).history := by
  have known (r : Record s B L) : ((result r cal).toOption == some (some true)) = true ↔ result r cal = .ok (some true) := by
    cases result r cal <;> simp [Except.toOption]
  simp only [confirmedCalendars,List.mem_filter,List.all_eq_true,known,confirmed_iff]

/-- При совпадении условий начисления разные суммы платежей, комиссии и
номера продаж не изменяют начисления за один период до этих платежей. -/
theorem same_period_amount {t : Sales K P I} (r : Record s B L) (q : Record t B L)
    (day : Nat) (cal : Calendar)
    (firstDate : legalDay r.wire.history.wire r.wire.reading = some (some day))
    (secondDate : legalDay q.wire.history.wire q.wire.reading = some (some day))
    (start : r.terms.startDay = q.terms.startDay) (regime : r.terms.regime = q.terms.regime)
    (base : r.terms.capitalization.base (r.wire.history.opening.debt r.wire.history.side) =
      q.terms.capitalization.base (q.wire.history.opening.debt q.wire.history.side))
    (rounding : r.terms.rounding = q.terms.rounding)
    (first : result r cal = .ok (some true)) (second : result q cal = .ok (some true)) :
    inferredAmount r.wire r.proposal = inferredAmount q.wire q.proposal := by
  have one := confirmed_amount r cal day firstDate first
  have two := confirmed_amount q cal day secondDate second
  have same : UseInterestConsistency.accrued (useHistory r.wire {r.terms with calendar := cal}) day =
      UseInterestConsistency.accrued (useHistory q.wire {q.terms with calendar := cal}) day := by
    simp only [UseInterestConsistency.accrued,useHistory,start,regime,base,rounding]
  exact Except.ok.inj (one.symm.trans (same.trans two))

deriving instance DecidableEq for InterestForUse.Benchmark

structure Period where
  startDay : Nat
  endDay : Nat
  benchmark : Option InterestForUse.Benchmark
  base : Nat
  rounding : CurrencyClause.Rounding
  deriving DecidableEq

def periodKey (r : Record s B L) : Option Period := do
  let some day ← legalDay r.wire.history.wire r.wire.reading | none
  if r.wire.cut.day < day then none else
    let base ← (r.terms.capitalization.base (r.wire.history.opening.debt r.wire.history.side)).toOption
    return ⟨r.terms.startDay,day,r.terms.regime.benchmark,base,r.terms.rounding⟩

private theorem key_fields (r : Record s B L) (p : Period) (key : periodKey r = some p) :
    legalDay r.wire.history.wire r.wire.reading = some (some p.endDay) ∧
    r.terms.startDay = p.startDay ∧ r.terms.regime.benchmark = p.benchmark ∧
    r.terms.capitalization.base (r.wire.history.opening.debt r.wire.history.side) = .ok p.base ∧
    r.terms.rounding = p.rounding := by
  cases date : legalDay r.wire.history.wire r.wire.reading with
  | none => simp [periodKey,date,bind,Option.bind] at key
  | some d =>
    cases d with
    | none => simp [periodKey,date,bind,Option.bind] at key
    | some day =>
      cases base : r.terms.capitalization.base (r.wire.history.opening.debt r.wire.history.side) with
      | error e => simp [periodKey,date,base,Except.toOption,bind,Option.bind] at key
      | ok n =>
        by_cases early : r.wire.cut.day < day <;> simp [periodKey,date,base,early,Except.toOption,bind,Option.bind] at key
        cases key
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def conflicts (r q : Record s B L) : Bool :=
  match periodKey r, periodKey q with
  | some x,some y => x == y && inferredAmount r.wire r.proposal != inferredAmount q.wire q.proposal
  | _,_ => false

theorem conflict_excludes (r q : Record s B L) (bad : conflicts r q = true) (cal : Calendar) :
    ¬ (result r cal = .ok (some true) ∧ result q cal = .ok (some true)) := by
  unfold conflicts at bad
  split at bad
  · rename_i x y k1 k2
    simp only [Bool.and_eq_true,beq_iff_eq] at bad
    obtain ⟨same,diff⟩ := bad
    subst y
    obtain ⟨d1,s1,b1,base1,r1⟩ := key_fields _ _ k1
    obtain ⟨d2,s2,b2,base2,r2⟩ := key_fields _ _ k2
    rintro ⟨one,two⟩
    have first := confirmed_amount _ cal _ d1 one
    have second := confirmed_amount _ cal _ d2 two
    have sameCalc : UseInterestConsistency.accrued (useHistory r.wire {r.terms with calendar := cal}) x.endDay =
        UseInterestConsistency.accrued (useHistory q.wire {q.terms with calendar := cal}) x.endDay := by
      simp only [UseInterestConsistency.accrued,useHistory,s1,s2,b1,b2,base1,base2,r1,r2,
        InterestForUse.interestOnDay,InterestForUse.Regime.rate]
    have := Except.ok.inj (first.symm.trans (sameCalc.trans second))
    simp [this] at diff
  · contradiction

/-- Один общий предварительный тест для всех предложенных календарей. -/
def conflictingRows (rows : List (Record s B L)) := rows.any (fun r => rows.any (conflicts r))

theorem conflicting_rows_exact (rows : List (Record s B L)) :
    conflictingRows rows = true ↔ ∃ r ∈ rows, ∃ q ∈ rows, conflicts r q = true := by
  simp [conflictingRows,List.any_eq_true]

theorem exclude_all_calendars (rows : List (Record s B L)) (bad : conflictingRows rows = true)
    (cal : Calendar) : ¬ ∀ r ∈ rows, result r cal = .ok (some true) := by
  obtain ⟨r,hr,q,hq,conflict⟩ := (conflicting_rows_exact rows).mp bad
  exact fun all => conflict_excludes r q conflict cal ⟨all r hr,all q hq⟩

/-- Календарь остаётся среди кандидатов, пока нет опровергающей проводки
или пары несовместимых начислений. Причина каждой ошибки сохраняется в ведомости. -/
def remainingCalendars (rows : List (Record s B L)) (calendars : List Calendar) :=
  if conflictingRows rows then [] else calendars.filter (fun cal => rows.all fun row => (result row cal).toOption != some (some false))

theorem remaining_exact (rows : List (Record s B L)) (calendars : List Calendar) (cal : Calendar) :
    cal ∈ remainingCalendars rows calendars ↔
      conflictingRows rows = false ∧ cal ∈ calendars ∧ ∀ r ∈ rows, result r cal ≠ .ok (some false) := by
  have known (r : Record s B L) : ((result r cal).toOption != some (some false)) = true ↔
      result r cal ≠ .ok (some false) := by cases result r cal <;> simp [Except.toOption]
  cases bad : conflictingRows rows <;> simp [remainingCalendars,bad,List.mem_filter,List.all_eq_true,known]

theorem confirmed_remains (rows : List (Record s B L)) (calendars : List Calendar)
    (confirmed : cal ∈ confirmedCalendars rows calendars) : cal ∈ remainingCalendars rows calendars := by
  obtain ⟨mem,ok⟩ := (common_calendar_exact ..).mp confirmed
  have all (r) (member : r ∈ rows) := (confirmed_iff r cal).mpr (ok r member)
  apply (remaining_exact ..).mpr
  refine ⟨?_,mem,fun r member => ?_⟩
  · cases h : conflictingRows rows with
    | false => rfl
    | true => exact False.elim (exclude_all_calendars rows h cal all)
  · rw [all r member]
    intro eq; cases eq

private def periodDays (start finish : Nat) :=
  (List.range (finish - start)).map (fun n => start + n + 1)

def days (r : Record s B L) :=
  match legalDay r.wire.history.wire r.wire.reading with
  | some (some day) => periodDays r.terms.startDay day
  | _ => []

private theorem fold_local (xs : List Nat) (f g : X → Nat → Except E X)
    (agree : ∀ n ∈ xs, ∀ x, f x n = g x n) (x : X) :
    xs.foldlM f x = xs.foldlM g x := by
  induction xs generalizing x with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.foldlM_cons,agree n (.head _) x]
    cases g x n with
    | error err => rfl
    | ok v => exact ih (fun i hi => agree i (.tail _ hi)) v

theorem result_local (r : Record s B L) (one two : Calendar)
    (agree : ∀ day ∈ days r, one day = two day) : result r one = result r two := by
  cases date : legalDay r.wire.history.wire r.wire.reading with
  | none => simp [result,checkStatement,date]
  | some d =>
    cases d with
    | none => simp [result,checkStatement,date]
    | some day =>
      have sums (base : Nat) :
          InterestForUse.accrueDays r.terms.startDay day
            (fun i => InterestForUse.interestOnDay base r.terms.regime (one i)) =
          InterestForUse.accrueDays r.terms.startDay day
            (fun i => InterestForUse.interestOnDay base r.terms.regime (two i)) := by
        unfold InterestForUse.accrueDays
        by_cases rev : day < r.terms.startDay
        · simp only [rev,if_true]; rfl
        · simp only [rev,if_false,bind,Except.bind,pure,Except.pure]
          apply fold_local
          intro n hn x
          rw [agree _ (by simpa only [days,date,periodDays] using
            List.mem_map_of_mem (fun n => r.terms.startDay + n + 1) hn)]
      simp only [result,checkStatement,date,UseInterestConsistency.close,useHistory,
        InterestForUse.Account.closePeriod,sums]

/-- Для каждого дня берётся значение из первой ведомости, которой нужен
этот день. Вне всех периодов сохраняется переданный исходный календарь. -/
def assemble (rows : List (Record s B L)) (outside : Calendar) (day : Nat) : InterestForUse.Day :=
  match rows with
  | [] => outside day
  | r :: rest => if day ∈ days r then r.terms.calendar day else assemble rest outside day

def agreeOnOverlaps (rows : List (Record s B L)) : Prop :=
  ∀ r ∈ rows, ∀ q ∈ rows, ∀ day ∈ days r, day ∈ days q → r.terms.calendar day = q.terms.calendar day

theorem assemble_exact (rows : List (Record s B L)) (outside : Calendar) :
    agreeOnOverlaps rows ↔ ∀ r ∈ rows, ∀ day ∈ days r, assemble rows outside day = r.terms.calendar day := by
  constructor
  · intro agree
    induction rows with
    | nil => simp
    | cons h t ih =>
      intro r hr day hd
      by_cases used : day ∈ days h
      · simpa [assemble,used] using agree h (.head _) r hr day used hd
      · rcases List.mem_cons.mp hr with eq | inside
        · subst r; contradiction
        · simpa [assemble,used] using ih (fun x hx y hy => agree x (.tail _ hx) y (.tail _ hy)) r inside day hd
  · intro exactAt r hr q hq day dr dq
    exact (exactAt r hr day dr).symm.trans (exactAt q hq day dq)

theorem assemble_results (rows : List (Record s B L)) (outside : Calendar) (agree : agreeOnOverlaps rows) :
    ∀ r ∈ rows, result r (assemble rows outside) = result r r.terms.calendar := by
  intro r hr
  exact result_local r _ _ ((assemble_exact rows outside).mp agree r hr)

deriving instance DecidableEq for InterestForUse.Year
deriving instance DecidableEq for InterestForUse.Day

def overlapsFit (rows : List (Record s B L)) : Bool :=
  rows.all fun r => rows.all fun q => (days r).all fun d =>
    decide (d ∈ days q → r.terms.calendar d = q.terms.calendar d)

theorem overlaps_fit_exact (rows : List (Record s B L)) :
    overlapsFit rows = true ↔ agreeOnOverlaps rows := by
  simp only [overlapsFit,agreeOnOverlaps,List.all_eq_true,decide_eq_true_eq]

theorem assemble_passes (rows : List (Record s B L)) (outside : Calendar)
    (compatible : overlapsFit rows = true)
    (localRuns : ∀ r ∈ rows, result r r.terms.calendar = .ok (some true)) :
    ∀ r ∈ rows, result r (assemble rows outside) = .ok (some true) := by
  intro r hr
  exact (assemble_results rows outside ((overlaps_fit_exact rows).mp compatible) r hr).trans (localRuns r hr)

private def sales : Sales Nat String Nat := ⟨"продавец","покупатель",
  ⟨1,17,120,8,.unsecured⟩,⟨2,18,120,8,.unsecured⟩,by decide⟩

private def rate (bps : Nat) : Calendar := fun _ => ⟨.common,none,some bps,none⟩

private def sample (side : Side) (paid fee accrued : Nat) : Record sales Nat String :=
  let a : Assessment (History sales Nat String) Reading :=
    ⟨⟨⟨sales.opening,{},{}⟩,⟨1,2,"Пермь",some 12,some 13⟩,fun _ => "Москва",side,paid⟩,
      ⟨12,0⟩,⟨12,0⟩,.sarbash⟩
  let terms : UseTerms := ⟨10,.revised (some .agreement),fun _ => ⟨.common,none,none,none⟩,.noClause,.exact⟩
  ⟨a,terms,fee,statementForAmount a fee 12 accrued⟩

private def firstSale := sample .first 11000 200 24
private def secondSale := sample .second 9000 15 48

#guard (confirmedCalendars [firstSale] [rate 3650,rate 7300]).length == 1
#guard (confirmedCalendars [secondSale] [rate 3650,rate 7300]).length == 1
#guard (confirmedCalendars [firstSale,secondSale] [rate 3650,rate 7300]).isEmpty
#guard (confirmedCalendars [firstSale,sample .second 9000 15 24] [rate 3650,rate 7300]).length == 1

private def missing : Calendar := fun _ => ⟨.common,none,none,none⟩
#guard (confirmedCalendars [firstSale,secondSale] [missing]).isEmpty
#guard (remainingCalendars [firstSale,secondSale] [missing]).isEmpty

#guard (remainingCalendars [firstSale,sample .second 9000 15 24] [missing]).length == 1
#guard conflicts firstSale {secondSale with terms := {secondSale.terms with regime := .revised (some .law)}}
#guard !(conflicts firstSale {secondSale with terms := {secondSale.terms with startDay := 11}})
#guard !(conflicts firstSale {secondSale with terms := {secondSale.terms with rounding := .agreedHalfUp}})
#guard !(conflicts firstSale {secondSale with wire := {secondSale.wire with cut := ⟨11,0⟩}})
#guard !(conflictingRows ([] : List (Record sales Nat String)))

private def dated (r : Record sales Nat String) (start finish bps : Nat) :=
  let a := r.wire
  let wire := {a.history.wire with creditedToCreditorBank := some finish,creditedToCreditorAccount := some finish}
  let observation := {a with history := {a.history with wire},cut := ⟨finish,0⟩,knownThrough := ⟨finish,0⟩}
  {r with wire := observation,terms := {r.terms with startDay := start,calendar := rate bps}}

private def earlier := dated firstSale 10 12 3650
private def later := dated secondSale 12 14 7300
private def overlap := dated secondSale 11 13 7300

#guard overlapsFit [earlier,later]
#guard !(overlapsFit [earlier,overlap])
#guard overlapsFit [earlier,dated firstSale 11 13 3650]
#guard (confirmedCalendars [earlier,later] [rate 3650,rate 7300]).isEmpty
#guard (confirmedCalendars [earlier,later] [assemble [earlier,later] missing]).length == 1
#guard (assemble [earlier,later] missing 15).keyBps.isNone

example (cal : Calendar) : ¬ (result firstSale cal = .ok (some true) ∧ result secondSale cal = .ok (some true)) := by
  rintro ⟨one,two⟩
  have amounts := same_period_amount firstSale secondSale 12 cal rfl rfl rfl rfl rfl rfl one two
  exact (by decide : (24 : Nat) ≠ 48) amounts

end Obligations.Audit.SharedRateCalendar
