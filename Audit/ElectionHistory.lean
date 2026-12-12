import Obligations.PenaltyRecovery

namespace Obligations.Audit.ElectionHistory
open Damages Damages.PenaltyRecovery Surety

private def step (previous : Option (Election K P A)) (e : Election K P A) :=
  match previous with
  | none => some e
  | some p => if e.effective.before p.effective then some e else previous

private theorem transitive {a b c : Moment} (ab : a.before b = false)
    (bc : b.before c = false) : a.before c = false := by
  simp [Moment.before] at *
  omega

private theorem reverseTime {a b : Moment} (h : a.before b = true) : b.before a = false := by
  simp [Moment.before] at *
  omega

private theorem first_from (xs : List (Election K P A)) (e : Election K P A) :
    ∃ f ∈ e :: xs, xs.foldl step (some e) = some f ∧
      ∀ r ∈ e :: xs, r.effective.before f.effective = false := by
  induction xs generalizing e with
  | nil => exact ⟨e,.head _,rfl,by intro r h; cases h with
                                    | head => simp [Moment.before]
                                    | tail _ no => contradiction⟩
  | cons x xs ih =>
    cases h : x.effective.before e.effective with
    | true =>
      obtain ⟨f,mem,run,first⟩ := ih x
      exact ⟨f,.tail _ mem,by simpa [List.foldl_cons,step,h] using run,
        fun r hr => (List.mem_cons.mp hr).elim
          (fun eq => eq ▸ transitive (reverseTime h) (first x (.head _))) (first r)⟩
    | false =>
      obtain ⟨f,mem,run,first⟩ := ih e
      refine ⟨f,?_,by simpa [List.foldl_cons,step,h] using run,?_⟩
      · rcases List.mem_cons.mp mem with rfl | m
        · exact .head _
        · exact .tail _ (.tail _ m)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | m
        · exact first _ (.head _)
        rcases List.mem_cons.mp m with rfl | tail
        · exact transitive h (first _ (.head _))
        · exact first _ (.tail _ tail)

private theorem listAny (xs ys : List T) (equiv : ∀ t, t ∈ xs ↔ t ∈ ys) (test : T → Bool) :
    xs.any test = ys.any test := by
  have hh : xs.any test = true ↔ ys.any test = true := by simp only [List.any_eq_true,equiv]
  revert hh
  cases xs.any test <;> cases ys.any test <;> decide

private theorem listEmpty (xs ys : List T) (equiv : ∀ t, t ∈ xs ↔ t ∈ ys) :
    xs.isEmpty = ys.isEmpty := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil y ((equiv y).mpr (.head _)))
  | cons x xs =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil x ((equiv x).mp (.head _)))
    | cons => rfl

theorem resolution_invariant [DecidableEq A] (xs ys pending other : List (Election K P A))
    (same : ∀ e, e ∈ xs ↔ e ∈ ys) (openRows : ∀ e, e ∈ pending ↔ e ∈ other) :
    resolveChoices xs pending = resolveChoices ys other := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [resolveChoices,firstEffective,listEmpty pending other openRows]
    | cons y ys => exact False.elim (List.not_mem_nil y ((same y).mpr (.head _)))
  | cons x xs =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil x ((same x).mp (.head _)))
    | cons y ys =>
      obtain ⟨a,ma,ra,early⟩ := first_from xs x
      obtain ⟨b,mb,rb,otherEarly⟩ := first_from ys y
      change firstEffective (x :: xs) = some a at ra
      change firstEffective (y :: ys) = some b at rb
      have ab := early b ((same b).mpr mb)
      have ba := otherEarly a ((same a).mp ma)
      have time : a.effective = b.effective := by
        have days : a.effective.day = b.effective.day := by simp [Moment.before] at *; omega
        have times : a.effective.withinDay = b.effective.withinDay := by simp [Moment.before,days] at ab ba; omega
        exact (show ∀ m n : Moment, m.day = n.day → m.withinDay = n.withinDay → m = n by
          rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ days times
      simp only [resolveChoices,ra,rb,time]
      by_cases remedy : a.remedy = b.remedy
      · simp only [remedy,listAny _ _ same,listAny _ _ openRows]
      · have left : (x :: xs).any (fun e => e.effective == b.effective && e.remedy != a.remedy) = true :=
          List.any_eq_true.mpr ⟨b,(same b).mpr mb,by simp [Ne.symm remedy]⟩
        have right : (y :: ys).any (fun e => e.effective == b.effective && e.remedy != b.remedy) = true :=
          List.any_eq_true.mpr ⟨a,(same a).mp ma,by simp [time,remedy]⟩
        simp [left,right]

private theorem same_first (f : Election K P A) (xs : List (Election K P A))
    (least : ∀ e ∈ xs, e.effective.before f.effective = false) :
    xs.foldl step (some f) = some f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [List.foldl_cons,step,least x (.head _)] using ih (fun e h => least e (.tail _ h))

/-- Независимый критерий определённого выбора. Для минимальной отметки
все подтверждённые меры совпадают, а спорная запись не может изменить
меру на этой или более ранней отметке. -/
theorem determined_exact [DecidableEq A] (xs pending : List (Election K P A)) (action : A) :
    resolveChoices xs pending = .ok (some action) ↔
      ∃ f ∈ xs, f.remedy = action ∧
        (∀ e ∈ xs, e.effective.before f.effective = false) ∧
        (∀ e ∈ xs, e.effective = f.effective → e.remedy = action) ∧
        (∀ e ∈ pending, f.effective.before e.effective = false → e.remedy = action) := by
  have check (f : Election K P A) (confirmed : List (Election K P A)) :
      ((confirmed.any (fun e => e.effective == f.effective && e.remedy != f.remedy)) = false ↔
        ∀ e ∈ confirmed, e.effective = f.effective → e.remedy = f.remedy) ∧
      ((pending.any (fun e => !f.effective.before e.effective && e.remedy != f.remedy)) = false ↔
        ∀ e ∈ pending, f.effective.before e.effective = false → e.remedy = f.remedy) := by
    have no (b : Bool) : b = false ↔ ¬ b = true := by cases b <;> decide
    constructor <;> rw [no,List.any_eq_true] <;> simp
  constructor
  · intro run
    cases xs with
    | nil => cases h : pending.isEmpty <;> simp [resolveChoices,firstEffective,h] at run
    | cons x xs =>
      obtain ⟨f,mem,first,least⟩ := first_from xs x
      change firstEffective (x :: xs) = some f at first
      simp only [resolveChoices,first] at run
      split at run
      · contradiction
      split at run
      · contradiction
      have act := Option.some.inj (Except.ok.inj run)
      subst action
      rename_i left right
      have neg (b : Bool) : (¬ b = true) → b = false := by cases b <;> decide
      exact ⟨f,mem,rfl,least,(check f _).1.mp (neg _ left),
        (check f (x :: xs)).2.mp (neg _ right)⟩
  · rintro ⟨f,mem,rfl,least,same,openRows⟩
    have equiv (e) : e ∈ xs ↔ e ∈ f :: xs := by
      exact ⟨fun h => .tail _ h,fun h => (List.mem_cons.mp h).elim (fun eq => eq ▸ mem) id⟩
    rw [resolution_invariant xs (f :: xs) pending pending equiv (fun _ => Iff.rfl),resolveChoices]
    have first : firstEffective (f :: xs) = some f := same_first f xs least
    have agree := (check f (f :: xs)).1.mpr (fun e he => same e ((equiv e).mpr he))
    simp [first,agree,(check f xs).2.mpr openRows]

private theorem same_filter (xs ys : List T) (equiv : ∀ t, t ∈ xs ↔ t ∈ ys) (test : T → Bool) :
    ∀ t, t ∈ xs.filter test ↔ t ∈ ys.filter test := by simp only [List.mem_filter,equiv,implies_true]

def belongs [DecidableEq K] [DecidableEq P] (ref : Ref K P) (cut : Moment) (e : Election K P A) :=
  e.ref == ref && e.byParty == ref.creditor && !e.effective.before ref.occurred && !cut.before e.effective

/-- В том числе при неустановленном выборе результат зависит только от
содержания записей. Дублирование той же записи не меняет вывода. -/
theorem atTime_invariant [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (x y : Choices K P A) (ref : Ref K P) (cut known : Moment)
    (complete : x.completeThrough.before cut = y.completeThrough.before cut)
    (same : ∀ e, belongs ref cut e = true → (e ∈ x.history ↔ e ∈ y.history)) :
    x.atTime ref cut known = y.atTime ref cut known := by
  let ex := x.history.filter (belongs ref cut)
  let ey := y.history.filter (belongs ref cut)
  have membership (e : Election K P A) : e ∈ ex ↔ e ∈ ey := by
    simp only [ex,ey,List.mem_filter]
    constructor <;> rintro ⟨mem,ok⟩
    · exact ⟨(same e ok).mp mem,ok⟩
    · exact ⟨(same e ok).mpr mem,ok⟩
  let yes := fun (e : Election K P A) => e.established.atTime known == some true
  let maybe := fun (e : Election K P A) => (e.established.atTime known).isNone
  have chronology := listAny ex ey membership (Election.invalidChronology known)
  have selection := resolution_invariant _ _ _ _ (same_filter ex ey membership yes) (same_filter ex ey membership maybe)
  unfold Choices.atTime
  dsimp only
  dsimp only [ex,ey,belongs] at chronology
  dsimp only [ex,ey,yes,maybe,belongs] at selection
  unfold belongs at chronology selection
  rw [complete,chronology,selection]

/-- Критерий применяется к исходному журналу с проверкой обеих дат,
полноты архива и хронологии каждого относящегося к делу подтверждения. -/
theorem atTime_determined [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (x : Choices K P A) (ref : Ref K P) (cut known : Moment) (action : A) :
    let rows := x.history.filter (belongs ref cut)
    let confirmed := rows.filter fun e => e.established.atTime known == some true
    let pending := rows.filter fun e => (e.established.atTime known).isNone
    x.atTime ref cut known = .ok (some action) ↔
      known.before cut = false ∧ x.completeThrough.before cut = false ∧
      rows.any (Election.invalidChronology known) = false ∧ ∃ f ∈ confirmed, f.remedy = action ∧
        (∀ e ∈ confirmed, e.effective.before f.effective = false) ∧
        (∀ e ∈ confirmed, e.effective = f.effective → e.remedy = action) ∧
        (∀ e ∈ pending, f.effective.before e.effective = false → e.remedy = action) := by
  intro rows confirmed pending
  rw [← determined_exact]
  unfold Choices.atTime
  dsimp only
  cases clock : known.before cut <;> cases full : x.completeThrough.before cut <;>
    cases dates : rows.any (Election.invalidChronology known) <;>
    dsimp only [rows] at dates <;> unfold belongs at dates <;>
    simp only [dates,clock,full,bind,Except.bind,pure,Except.pure,MonadExceptOf.throw,
      Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,true_and,false_and]
  all_goals try simp
  dsimp only [confirmed,pending,rows]
  unfold belongs
  split <;> simp_all

private theorem sameMoment {a b : Moment} (ab : a.before b = false) (ba : b.before a = false) : a = b := by
  cases a; cases b; simp [Moment.before] at *; congr 1 <;> omega

/-- Подтверждённое заявление служит достаточным ориентиром, даже когда
позднее подтверждается ещё более раннее заявление о той же мере. -/
theorem anchored_exact [DecidableEq A] (confirmed pending : List (Election K P A)) (action : A) :
    resolveChoices confirmed pending = .ok (some action) ↔
      ∃ f ∈ confirmed, ∀ e, (e ∈ confirmed ∨ e ∈ pending) →
        f.effective.before e.effective = false → e.remedy = action := by
  rw [determined_exact]
  constructor
  · rintro ⟨f,mem,_,least,ties,openRows⟩
    refine ⟨f,mem,fun e he before => ?_⟩
    rcases he with yes | maybe
    · exact ties e yes (sameMoment (least e yes) before)
    · exact openRows e maybe before
  · rintro ⟨f,mem,all⟩
    cases confirmed with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨g,mg,_,least⟩ := first_from xs x
      have fg := least f mem
      refine ⟨g,mg,all g (Or.inl mg) fg,least,?_,?_⟩
      · intro e he time
        exact all e (Or.inl he) (time ▸ fg)
      · intro e he t
        exact all e (Or.inr he) (transitive fg t)

private theorem known_persists (ev : ClaimTransfer.Statutory.Evidence) (advance : k₂.before k₁ = false)
    (yes : ev.atTime k₁ = some b) : ev.atTime k₂ = some b := by
  cases ev with
  | pending => contradiction
  | decided v when =>
    cases t : k₁.before when with
    | true => simp [ClaimTransfer.Statutory.Evidence.atTime,t] at yes
    | false => simpa [ClaimTransfer.Statutory.Evidence.atTime,transitive advance t] using
                 (show some v = some b by simpa [ClaimTransfer.Statutory.Evidence.atTime,t] using yes)

private theorem belongs_move [DecidableEq K] [DecidableEq P] {ref : Ref K P}
    {e : Election K P A} (h : belongs ref old e = true) (t : newCut.before e.effective = false) :
    belongs ref newCut e = true := by simp_all [belongs]

def confirmedAt [DecidableEq K] [DecidableEq P] (x : Choices K P A)
    (ref : Ref K P) (cut known : Moment) (e : Election K P A) :=
  e ∈ x.history ∧ belongs ref cut e = true ∧ e.established.atTime known = some true

def liveAt [DecidableEq K] [DecidableEq P] (x : Choices K P A)
    (ref : Ref K P) (cut known : Moment) (e : Election K P A) :=
  e ∈ x.history ∧ belongs ref cut e = true ∧ e.established.atTime known ≠ some false

private theorem archive_anchor [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (x : Choices K P A) (ref : Ref K P) (cut known : Moment) (action : A) :
    x.atTime ref cut known = .ok (some action) ↔
      known.before cut = false ∧ x.completeThrough.before cut = false ∧
      (x.history.filter (belongs ref cut)).any (Election.invalidChronology known) = false ∧
      ∃ f, confirmedAt x ref cut known f ∧ ∀ e, liveAt x ref cut known e →
        f.effective.before e.effective = false → e.remedy = action := by
  have criteria := atTime_determined x ref cut known action
  dsimp only at criteria
  rw [← determined_exact,anchored_exact] at criteria
  rw [criteria]
  repeat apply and_congr_right; intro _
  apply exists_congr
  intro f
  simp only [confirmedAt,liveAt,List.mem_filter,beq_iff_eq,and_assoc]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro e
  cases h : e.established.atTime known with
  | none => simp
  | some b => cases b <;> simp

/-- Подтверждения и опровержения могут дополняться между срезами.
Сохраняются подтверждённые записи; у каждой ещё возможной старой
декларации имеется ранее учтённая версия с той же отметкой и мерой. -/
theorem persists_refined [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (x y : Choices K P A) (ref : Ref K P) (old newCut k₁ k₂ : Moment) (action : A)
    (clock : k₂.before newCut = false) (complete : y.completeThrough.before newCut = false)
    (validDates : (y.history.filter (belongs ref newCut)).any (Election.invalidChronology k₂) = false)
    (keep : ∀ f, confirmedAt x ref old k₁ f → ∃ g, confirmedAt y ref newCut k₂ g ∧
      g.effective = f.effective ∧ g.remedy = f.remedy)
    (covered : ∀ g, liveAt y ref newCut k₂ g → old.before g.effective = false →
      ∃ f, liveAt x ref old k₁ f ∧ f.effective = g.effective ∧ f.remedy = g.remedy)
    (chosen : x.atTime ref old k₁ = .ok (some action)) :
    y.atTime ref newCut k₂ = .ok (some action) := by
  obtain ⟨_,_,_,f,confirmed,all⟩ := (archive_anchor ..).mp chosen
  obtain ⟨g,hg,time,_⟩ := keep f confirmed
  apply (archive_anchor ..).mpr
  refine ⟨clock,complete,validDates,g,hg,fun e he earlier => ?_⟩
  have oldTime : old.before f.effective = false := by
    have := confirmed.2.1; simp [belongs] at this; exact this.2
  rw [time] at earlier
  obtain ⟨p,hp,tp,rp⟩ := covered e he (transitive oldTime earlier)
  exact rp ▸ all p hp (tp ▸ earlier)

/-- Если архив полностью охватывает новый срез, а хронология новых сведений
правильна, последующие события и раскрытие уже учтённых доказательств
сохраняют установленный выбор. Записи по старому срезу можно переставлять
и дублировать. -/
theorem persists [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (x y : Choices K P A) (ref : Ref K P) (old newCut k₁ k₂ : Moment) (action : A)
    (advance : newCut.before old = false) (knowledge : k₂.before k₁ = false)
    (clock : k₂.before newCut = false) (complete : y.completeThrough.before newCut = false)
    (archive : ∀ e, belongs ref old e = true → (e ∈ x.history ↔ e ∈ y.history))
    (validDates : (y.history.filter (belongs ref newCut)).any (Election.invalidChronology k₂) = false)
    (chosen : x.atTime ref old k₁ = .ok (some action)) :
    y.atTime ref newCut k₂ = .ok (some action) := by
  apply persists_refined x y ref old newCut k₁ k₂ action clock complete validDates _ _ chosen
  · rintro f ⟨entry,hr,yes⟩
    have oldTime : old.before f.effective = false := by simp [belongs] at hr; exact hr.2
    exact ⟨f,⟨(archive f hr).mp entry,belongs_move hr (transitive advance oldTime),
      known_persists _ knowledge yes⟩,rfl,rfl⟩
  · rintro e ⟨entry,hr,live⟩ past
    have oldRow := belongs_move hr past
    exact ⟨e,⟨(archive e oldRow).mpr entry,oldRow,fun no => live (known_persists _ knowledge no)⟩,rfl,rfl⟩

section Examples
private def episode : Ref Nat Nat := ⟨1,2,3,4,5,⟨1,0⟩⟩
private def declaration (time : Moment) (action : Remedy) (evidence : ClaimTransfer.Statutory.Evidence) :
    Election Nat Nat Remedy := ⟨episode,episode.creditor,action,time,evidence⟩
private def first := declaration ⟨3,1⟩ .penalty (.decided true ⟨3,1⟩)
private def read (rows : List (Election Nat Nat Remedy)) :=
  (Choices.mk ⟨4,0⟩ rows).atTime episode ⟨4,0⟩ ⟨4,0⟩

example : read [declaration ⟨3,0⟩ .damages .pending,first] = .error .electionEvidence ∧
    read [declaration ⟨3,0⟩ .penalty .pending,first] = .ok (some .penalty) ∧
    read [declaration ⟨3,2⟩ .damages .pending,first,first] = .ok (some .penalty) ∧
    read [first,declaration ⟨3,1⟩ .damages (.decided true ⟨3,1⟩)] = .error .conflictingElections ∧
    read [first,declaration ⟨3,2⟩ .damages (.decided true ⟨3,1⟩)] = .error .chronology := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
private def later (rows : List (Election Nat Nat Remedy)) (known : Moment) :=
  (Choices.mk ⟨6,0⟩ rows).atTime episode ⟨6,0⟩ known

example :
    let sameMeasure := declaration ⟨2,0⟩ .penalty (.decided true ⟨5,0⟩)
    let otherMeasure := declaration ⟨2,0⟩ .damages (.decided true ⟨5,0⟩)
    let newVote := declaration ⟨5,1⟩ .damages (.decided true ⟨5,1⟩)
    read [first,sameMeasure] = .ok (some .penalty) ∧
    later [sameMeasure,newVote,first] ⟨6,0⟩ = .ok (some .penalty) ∧
    read [first,otherMeasure] = .error .electionEvidence ∧
    later [first,otherMeasure,newVote] ⟨6,0⟩ = .ok (some .damages) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Examples

end Obligations.Audit.ElectionHistory
