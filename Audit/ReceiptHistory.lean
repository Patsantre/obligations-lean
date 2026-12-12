import Audit.ScheduleBalance

namespace Obligations.Audit.ReceiptHistory
open Damages
open Surety (Moment)

private def collect [DecidableEq α] : List α → List α → List α
  | [], seen => seen
  | x :: xs, seen => collect xs (if x ∈ seen then seen else x :: seen)

private theorem canonical [DecidableEq K] [DecidableEq P] (f : File K P) (cut known : Moment)
    (pick : Credit K → Bool) (ok : f.entries cut known pick = .ok out) :
    out = collect ((f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)).filter (fun row => pick row.credit)) [] := by
  let rows := f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)
  have run (step : Receipt K P → List (Receipt K P) → Except (Issue K) (ForInStep (List (Receipt K P))))
      (done : (List.forIn.loop step rows []).bind (fun rs => .ok rs) = .ok out)
      (shape : ∀ x seen, (∀ y ∈ seen, y ∈ rows) → (∃ e, step x seen = .error e) ∨
        step x seen = .ok (.yield (if pick x.credit && decide (x ∉ seen) then x :: seen else seen))) :
      out = collect (rows.filter (fun x => pick x.credit)) [] := by
    have loop (xs seen : List (Receipt K P)) (sub : ∀ y ∈ xs, y ∈ rows) (prev : ∀ y ∈ seen, y ∈ rows)
        (h : List.forIn.loop step xs seen = .ok out) : out = collect (xs.filter (fun x => pick x.credit)) seen := by
      induction xs generalizing seen with
      | nil => cases h; rfl
      | cons x xs ih =>
        rcases shape x seen prev with ⟨e,fail⟩ | advance
        · simp [List.forIn.loop,fail,bind,Except.bind] at h
        · cases chosen : pick x.credit <;> by_cases mem : x ∈ seen <;>
            simp [List.forIn.loop,advance,chosen,mem,bind,Except.bind] at h <;>
            simp [List.filter,collect,chosen,mem] <;> apply ih _ (fun y hy => sub y (.tail _ hy)) _ h
          all_goals first | exact prev | simpa only [List.mem_cons,forall_eq_or_imp] using And.intro (sub x (.head _)) prev
    cases actual : List.forIn.loop step rows [] with
    | error e => simp [actual,Except.bind] at done
    | ok picked => simp [actual,Except.bind] at done; subst picked; exact loop rows [] (fun _ h => h) (by simp) actual
  apply run _ ok
  intro x seen prev
  dsimp only
  cases take : pick x.credit <;> simp only [take,Bool.not_true,Bool.not_false,Bool.false_eq_true, if_false,if_true,Bool.false_and,Bool.true_and]
  case false => exact Or.inr rfl
  repeat' first | split | simp only [bind,Except.bind,pure,Except.pure]
  all_goals simp_all [List.any_eq_true]
  all_goals exfalso
  · rename_i unique same absent
    obtain ⟨y,mem,id⟩ := same
    exact absent (unique y (prev y mem) id ▸ mem)
  all_goals exact (by rename_i mem; exact (‹∀ y ∈ seen, ¬ (Receipt.id y = x.id)› x mem) rfl)

/-- В успешной выписке квитанция присутствует ровно тогда, когда она
есть в исходном журнале, относится к требованию, дате и виду зачёта. -/
theorem mem_entries [DecidableEq K] [DecidableEq P] (f : File K P) (cut known : Moment)
    (pick : Credit K → Bool) (checked : f.entries cut known pick = .ok rows) (r : Receipt K P) :
    r ∈ rows ↔ r ∈ f.receipts ∧ r.ref = f.ref ∧ cut.before r.when = false ∧ pick r.credit = true := by
  have membership (xs acc : List (Receipt K P)) : r ∈ collect xs acc ↔ r ∈ xs ∨ r ∈ acc := by
    induction xs generalizing acc with
    | nil => simp [collect]
    | cons x xs ih =>
      by_cases existsAlready : x ∈ acc
      · simp only [collect,if_pos existsAlready,ih,List.mem_cons]
        exact ⟨fun h => h.elim (fun v => Or.inl (Or.inr v)) Or.inr,fun h => by
          rcases h with (rfl | v) | v
          · exact Or.inr existsAlready
          · exact Or.inl v
          · exact Or.inr v⟩
      · simp [collect,existsAlready,ih,List.mem_cons,or_comm,or_left_comm,or_assoc]
  rw [canonical f cut known pick checked]
  simp [membership,List.mem_filter,and_assoc]

private theorem collect_filter [DecidableEq α] (p : α → Bool) (xs acc : List α) :
    (collect xs acc).filter p = collect (xs.filter p) (acc.filter p) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> by_cases mem : x ∈ acc <;>
      simp [collect,List.filter,h,mem,ih,List.mem_filter]

/-- Отбор назначения из полной проверенной ведомости сохраняет порядок
и тот же состав записей, что и отдельная проверка этого назначения. -/
theorem selected_from_all [DecidableEq K] [DecidableEq P] (f : File K P) (cut known : Moment)
    (pick : Credit K → Bool) (allRows : f.entries cut known = .ok xs)
    (selected : f.entries cut known pick = .ok ys) :
    ys = xs.filter (fun row => pick row.credit) := by
  have keep (rs : List (Receipt K P)) : rs.filter (fun _ => true) = rs := by
    induction rs with
    | nil => rfl
    | cons x xs ih => simp [List.filter,ih]
  rw [canonical _ _ _ _ allRows,canonical _ _ _ _ selected,collect_filter]
  simp [keep]

/-- Любой запрос по видам зачёта успешно читается из полностью
проверенной выписки на том же срезе. -/
theorem select_checked [DecidableEq K] [DecidableEq P] (f : File K P) (cut known : Moment)
    (pick : Credit K → Bool) (allRows : f.entries cut known = .ok out) :
    f.entries cut known pick = .ok (out.filter fun r => pick r.credit) := by
  let keep := fun (r : Receipt K P) => pick r.credit
  let rows := f.receipts.filter (fun r => r.ref == f.ref && !cut.before r.when)
  let Step := Receipt K P → List (Receipt K P) → Except (Issue K) (ForInStep (List (Receipt K P)))
  have run (full sub : Step)
      (fullRead : (List.forIn.loop full rows []).bind (fun rs => .ok rs) = .ok out)
      (advance : ∀ x seen next, (∀ y ∈ seen, y ∈ rows) → full x seen = .ok next →
        ∃ acc, next = .yield acc ∧ (acc = seen ∨ acc = x :: seen) ∧
          sub x (seen.filter keep) = .ok (.yield (acc.filter keep))) :
      (List.forIn.loop sub rows []).bind (fun rs => .ok rs) = .ok (out.filter keep) := by
    have loop (xs seen : List (Receipt K P)) (inRows : ∀ y ∈ xs, y ∈ rows) (previous : ∀ y ∈ seen, y ∈ rows)
        (read : List.forIn.loop full xs seen = .ok out) :
        List.forIn.loop sub xs (seen.filter keep) = .ok (out.filter keep) := by
      induction xs generalizing seen with
      | nil => cases read; rfl
      | cons x xs ih =>
        cases h : full x seen with
        | error e => simp [List.forIn.loop,h,bind,Except.bind] at read
        | ok next =>
          obtain ⟨acc,rfl,parts,one⟩ := advance x seen next previous h
          simp only [List.forIn.loop,h,one,bind,Except.bind] at read ⊢
          apply ih acc (fun y hy => inRows y (.tail _ hy)) _ read
          rcases parts with rfl | rfl
          · exact previous
          · simpa only [List.mem_cons,forall_eq_or_imp] using And.intro (inRows x (.head _)) previous
    cases checked : List.forIn.loop full rows [] with
    | error e => simp [checked,Except.bind] at fullRead
    | ok rs =>
      simp [checked,Except.bind] at fullRead
      cases fullRead
      have result : List.forIn.loop sub rows [] = .ok (out.filter keep) := loop rows [] (fun _ h => h) (by simp) checked
      rw [result]; rfl
  apply run _ _ allRows
  intro x seen next prev valid
  dsimp only at valid ⊢
  let idMatch := fun (y : Receipt K P) => y.id == x.id
  have dup (chosen : keep x = true)
      (noConflict : rows.any (fun y => y.id == x.id && y != x) = false) :
      (seen.filter keep).any idMatch = seen.any idMatch := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_filter]
    constructor
    · rintro ⟨y,⟨mem,_⟩,id⟩; exact ⟨y,mem,id⟩
    · rintro ⟨y,mem,id⟩
      have eq : y = x := by
        apply Classical.byContradiction
        intro unequal
        have conflict : rows.any (fun y => y.id == x.id && y != x) = true := List.any_eq_true.mpr ⟨y,prev y mem,by simpa [idMatch,unequal] using id⟩
        rw [noConflict] at conflict
        contradiction
      exact ⟨y,⟨mem,eq ▸ chosen⟩,id⟩
  cases time : x.when.before f.ref.occurred || x.known.before x.when <;>
    try (simp [time,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at valid; done)
  cases late : known.before x.known <;>
    try (simp [time,late,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at valid; done)
  cases currency : x.currency != f.market.currency <;>
    try (simp [time,late,currency,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at valid; done)
  cases bad : rows.any (fun y => y.id == x.id && y != x) <;>
    try (dsimp only [rows] at bad; simp [time,late,currency,bad,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at valid; done)
  have clean := bad
  dsimp only [rows] at clean
  simp only [time,late,currency,clean,Bool.not_true,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure] at valid
  cases duplicate : seen.any idMatch <;> dsimp only [idMatch] at duplicate <;>
    simp only [duplicate,Bool.false_eq_true,if_true,if_false] at valid
  all_goals cases chosen : keep x
  all_goals try have filtered := (dup chosen bad).trans duplicate
  all_goals dsimp only [keep] at chosen
  all_goals try dsimp only [idMatch] at filtered
  all_goals simp only [chosen,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,time,late,
    currency,clean,bind,Except.bind,pure,Except.pure] at valid ⊢
  all_goals try simp only [filtered,Bool.false_eq_true,if_true,if_false]
  all_goals repeat' (split at valid <;> try simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at valid)
  all_goals cases valid
  all_goals first
    | exact ⟨_,rfl,Or.inl rfl,by simp_all [keep,pure,Except.pure,bind,Except.bind]⟩
    | exact ⟨_,rfl,Or.inr rfl,by simp_all [keep,pure,Except.pure,bind,Except.bind,List.filter]⟩

/-- Оба успешных среза одной ведомости включают одни и те же квитанции до
ранней даты включительно, с тем же порядком и устранением дубликатов. -/
theorem earlier_selected [DecidableEq K] [DecidableEq P] (f : File K P)
    (early late seenEarly seenLate : Moment) (order : late.before early = false)
    (pick : Credit K → Bool) (first : f.entries early seenEarly pick = .ok xs) (second : f.entries late seenLate pick = .ok ys) :
    xs = ys.filter (fun r => !early.before r.when) := by
  rw [canonical _ _ _ _ first,canonical _ _ _ _ second,collect_filter]
  congr 1
  induction f.receipts with
  | nil => rfl
  | cons r rs ih =>
    have timely : early.before r.when = false → late.before r.when = false := by
      simp [Moment.before] at order ⊢
      omega
    cases picked : pick r.credit <;> cases a : r.ref == f.ref <;> cases b : early.before r.when <;> cases c : late.before r.when <;>
      first | exact False.elim (by simpa [c] using timely b) | simp [List.filter,a,b,c,ih,picked]

theorem earlier_entries [DecidableEq K] [DecidableEq P] (f : File K P)
    (early late seenEarly seenLate : Moment) (order : late.before early = false)
    (first : f.entries early seenEarly = .ok xs) (second : f.entries late seenLate = .ok ys) :
    xs = ys.filter (fun r => !early.before r.when) :=
  earlier_selected f early late seenEarly seenLate order (fun _ => true) first second

end Obligations.Audit.ReceiptHistory
