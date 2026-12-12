import Audit.ChoiceLossBook
import Obligations.PublicAct

namespace Obligations.Audit.PublicActRegister
open PublicAct Discharge
open Surety (Moment)

private abbrev State (P : Type) :=
  MProd (List (String × Status)) (MProd (Book String P) (Book String P))

/-- Каждый акт реестра имеет собственную успешную оценку по исходной книге. -/
inductive Matches [DecidableEq P] (base : Book String P) (cut seen : Moment) :
    List (Ban P) → List (String × Status) → Prop
  | nil : Matches base cut seen [] []
  | cons {act effect acts rows} : act.assess base cut seen = .ok effect →
      (∀ b ∈ acts, b.id ≠ act.id) → Matches base cut seen acts rows → Matches base cut seen (act :: acts) ((act.id,effect.status) :: rows)

private theorem checked_loop [DecidableEq P] (base : Book String P) (cut seen : Moment)
    (step : Ban P → State P → Except (Damages.Issue String) (ForInStep (State P)))
    (shape : ∀ a s, (∃ e, step a s = .error e) ∨ ∃ effect books,
      s.fst.lookup a.id = none ∧ a.assess base cut seen = .ok effect ∧ step a s = .ok (.yield ⟨(a.id,effect.status)::s.fst,books⟩))
    (acts : List (Ban P)) (s out : State P) (run : List.forIn.loop step acts s = .ok out) :
    (∀ a ∈ acts, s.fst.lookup a.id = none) ∧
      ∃ rows, Matches base cut seen acts rows ∧ out.fst.reverse = s.fst.reverse ++ rows := by
  induction acts generalizing s with
  | nil => cases run; exact ⟨by simp,[],.nil,by simp⟩
  | cons a rest ih =>
    rcases shape a s with ⟨e,fail⟩ | ⟨effect,books,fresh,value,next⟩
    · simp [List.forIn.loop,fail,bind,Except.bind] at run
    · have tail := ih ⟨(a.id,effect.status)::s.fst,books⟩ (by
        simpa [List.forIn.loop,next,bind,Except.bind] using run)
      obtain ⟨unused,rows,matchRows,eq⟩ := tail
      have distinct (b) (mem : b ∈ rest) : b.id ≠ a.id := by
        intro same
        have no := unused b mem
        simp [List.lookup,same] at no
      constructor
      · intro b mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact fresh
        · simpa [List.lookup,(beq_eq_false_iff_ne _ _).mpr (distinct b later)] using unused b later
      · exact ⟨_,.cons value distinct matchRows,by simpa [List.append_assoc] using eq⟩

theorem project_register [DecidableEq P] (base : Book String P) (acts : List (Ban P)) (cut seen : Moment)
    (built : project base acts cut seen = .ok result) :
    Matches base cut seen (acts.filter (fun a => !cut.before a.issued)).eraseDups result.assessments ∧
      result.cut = cut ∧ result.asOf = seen := by
  let issued := (acts.filter (fun a => !cut.before a.issued)).eraseDups
  let start : State P := ⟨[],base.throughDate cut,base.throughDate cut⟩
  have fromRun (step : Ban P → State P → Except (Damages.Issue String) (ForInStep (State P)))
      (ok : (List.forIn.loop step issued start).bind (fun s =>
        .ok (Result.mk s.snd.fst s.snd.snd s.fst.reverse cut seen)) = .ok result)
      (shape : ∀ a s, (∃ e, step a s = .error e) ∨ ∃ effect books,
        s.fst.lookup a.id = none ∧ a.assess base cut seen = .ok effect ∧ step a s = .ok (.yield ⟨(a.id,effect.status)::s.fst,books⟩)) :
      Matches base cut seen issued result.assessments ∧ result.cut = cut ∧ result.asOf = seen := by
    cases run : List.forIn.loop step issued start with
    | error err => simp [run,Except.bind] at ok
    | ok out =>
      simp [run,Except.bind] at ok
      subst result
      obtain ⟨_,rows,matchRows,eq⟩ := checked_loop base cut seen step shape issued start out run
      exact ⟨by simpa [eq,start] using matchRows,rfl,rfl⟩
  unfold project at built
  split at built
  · contradiction
  apply fromRun _ built
  intro a s
  dsimp only
  repeat' first | split | simp only [bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure]
  all_goals first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr ⟨_,_,by simp_all,by assumption,rfl⟩

theorem Matches.lookup_iff [DecidableEq P] {base : Book String P} {cut seen : Moment}
    (matched : Matches base cut seen acts rows) (id : String) (status : Status) :
    rows.lookup id = some status ↔ ∃ a ∈ acts, ∃ effect, a.id = id ∧
      a.assess base cut seen = .ok effect ∧ effect.status = status := by
  induction matched with
  | nil => simp [List.lookup]
  | @cons act effect acts rows value distinct _ ih =>
    cases same : id == act.id with
    | true =>
      have key := eq_of_beq same
      simp only [List.lookup,same,Option.some.injEq]
      constructor
      · intro st
        exact ⟨act,.head _,effect,key.symm,value,st⟩
      · rintro ⟨a,member,e,identity,read,st⟩
        rcases List.mem_cons.mp member with rfl | later
        · rw [value] at read
          cases read
          exact st
        · exact False.elim (distinct _ later (identity.trans key))
    | false =>
      simp only [List.lookup,same]
      rw [ih]
      constructor
      · rintro ⟨a,mem,w⟩
        exact ⟨a,.tail _ mem,w⟩
      · rintro ⟨a,mem,e,key,read,st⟩
        rcases List.mem_cons.mp mem with rfl | later
        · simp [key] at same
        · exact ⟨a,later,e,key,read,st⟩

theorem erase_members [BEq X] [LawfulBEq X] (x : X) (xs : List X) :
    x ∈ xs.eraseDups ↔ x ∈ xs := by
  have rev (ys : List X) : x ∈ ys.reverse ↔ x ∈ ys := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [List.reverse_cons,ChoiceLossBook.mem_append,List.mem_cons,ih,or_comm]
  have elem (y : X) (ys : List X) : ys.elem y = true ↔ y ∈ ys := by
    induction ys with
    | nil => simp [List.elem]
    | cons z zs ih =>
      cases eq : y == z with
      | true => simp [List.elem,eq,List.mem_cons,eq_of_beq eq]
      | false => simp [List.elem,eq,List.mem_cons,ih,(beq_eq_false_iff_ne _ _).mp eq]
  have loop (ys acc : List X) : x ∈ List.eraseDups.loop ys acc ↔ x ∈ ys ∨ x ∈ acc := by
    induction ys generalizing acc with
    | nil => simp [List.eraseDups.loop,rev]
    | cons y ys ih =>
      cases seen : acc.elem y with
      | false => simp [List.eraseDups.loop,seen,ih,List.mem_cons,or_assoc,or_comm,or_left_comm]
      | true =>
        have mem := (elem y acc).mp seen
        simp only [List.eraseDups.loop,seen,ih,List.mem_cons]
        exact ⟨fun h => h.elim (fun v => .inl (.inr v)) Or.inr,fun h => h.elim
          (fun v => v.elim (fun e => .inr (e ▸ mem)) Or.inl) Or.inr⟩
  simpa [List.eraseDups] using loop xs []

theorem project_lookup [DecidableEq P] (base : Book String P) (acts : List (Ban P))
    (cut seen : Moment) (built : project base acts cut seen = .ok result) (id : String) (status : Status) :
    result.assessments.lookup id = some status ↔ ∃ a ∈ acts, cut.before a.issued = false ∧
      ∃ effect, a.id = id ∧ a.assess base cut seen = .ok effect ∧ effect.status = status := by
  rw [((project_register base acts cut seen built).1.lookup_iff id status)]
  simp [erase_members,List.mem_filter,and_assoc]

theorem projected_member [DecidableEq P] (base : Book String P) (acts : List (Ban P))
    (cut seen : Moment) (built : project base acts cut seen = .ok result)
    (a : Ban P) (member : a ∈ acts) (issued : cut.before a.issued = false) :
    ∃ effect, a.assess base cut seen = .ok effect ∧ result.assessments.lookup a.id = some effect.status := by
  obtain ⟨matched,_,_⟩ := project_register base acts cut seen built
  have evaluated {xs rows} (m : Matches base cut seen xs rows) (mem : a ∈ xs) :
      ∃ effect, a.assess base cut seen = .ok effect := by
    induction m with
    | nil => contradiction
    | cons val _ _ ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_,val⟩
      · exact ih tail
  obtain ⟨effect,ok⟩ := evaluated matched (by simp [erase_members,List.mem_filter,member,issued])
  exact ⟨effect,ok,(project_lookup base acts cut seen built a.id effect.status).mpr
    ⟨a,member,issued,effect,rfl,ok,rfl⟩⟩

/-- Две успешно построенные ведомости совпадают по идентификатору, если
на дату среза в обеих перечислены одни и те же акты с этим номером. -/
theorem lookup_agrees [DecidableEq P] (base : Book String P) (left right : List (Ban P))
    (cut seen : Moment) (l : project base left cut seen = .ok first)
    (r : project base right cut seen = .ok second) (id : String)
    (same : ∀ a : Ban P, a.id = id → cut.before a.issued = false → (a ∈ left ↔ a ∈ right)) :
    first.assessments.lookup id = second.assessments.lookup id := by
  have move (s : Status) : first.assessments.lookup id = some s ↔ second.assessments.lookup id = some s := by
    rw [project_lookup base left cut seen l,project_lookup base right cut seen r]
    constructor
    · rintro ⟨a,mem,issued,e,key,ok,st⟩
      exact ⟨a,(same a key issued).mp mem,issued,e,key,ok,st⟩
    · rintro ⟨a,mem,issued,e,key,ok,st⟩
      exact ⟨a,(same a key issued).mpr mem,issued,e,key,ok,st⟩
  cases lv : first.assessments.lookup id with
  | some s => exact ((move s).mp lv).symm
  | none =>
    cases rv : second.assessments.lookup id with
    | none => rfl
    | some s => have impossible := (move s).mpr rv; rw [lv] at impossible; contradiction

/-- Отчёт охватывает также идентификаторы, встречающиеся только в одной
ведомости. Каждое различие выдаётся со статусами обеих сторон. -/
def differences (first second : Result P) :=
  let ids := (first.assessments.map Prod.fst ++ second.assessments.map Prod.fst).eraseDups
  (ids.filter (fun id => first.assessments.lookup id != second.assessments.lookup id)).map
    (fun id => (id,first.assessments.lookup id,second.assessments.lookup id))

private theorem lookup_listed (rows : List (String × Status)) (id : String)
    (value : rows.lookup id = some status) : id ∈ rows.map Prod.fst := by
  induction rows with
  | nil => contradiction
  | cons row rest ih =>
    cases eq : id == row.1 with
    | true => simp [List.mem_cons,eq_of_beq eq]
    | false =>
      apply List.Mem.tail
      exact ih (by simpa [List.lookup,eq] using value)

theorem differences_exact (first second : Result P) (id : String) (l r : Option Status) :
    (id,l,r) ∈ differences first second ↔ first.assessments.lookup id = l ∧
      second.assessments.lookup id = r ∧ l ≠ r := by
  constructor
  · intro mem
    obtain ⟨key,found,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨rfl,rfl,by simpa using (List.mem_filter.mp found).2⟩
  · rintro ⟨left,right,diff⟩
    apply List.mem_map.mpr
    refine ⟨id,List.mem_filter.mpr ⟨?_,by simpa [left,right] using diff⟩,by simp [left,right]⟩
    apply (erase_members ..).mpr
    apply (ChoiceLossBook.mem_append ..).mpr
    cases l with
    | some _ => exact Or.inl (lookup_listed _ _ left)
    | none =>
      cases r with
      | none => contradiction
      | some _ => exact Or.inr (lookup_listed _ _ right)

theorem differences_empty (first second : Result P) :
    differences first second = [] ↔ ∀ id, first.assessments.lookup id = second.assessments.lookup id := by
  constructor
  · intro empty id
    apply Classical.byContradiction
    intro diff
    have mem := (differences_exact first second id _ _).mpr ⟨rfl,rfl,diff⟩
    rw [empty] at mem
    contradiction
  · intro same
    cases eq : differences first second with
    | nil => rfl
    | cons row rest =>
      obtain ⟨id,l,r⟩ := row
      have mem : (id,l,r) ∈ differences first second := eq ▸ List.Mem.head _
      obtain ⟨left,right,diff⟩ := (differences_exact ..).mp mem
      exact False.elim (diff (left.symm.trans ((same id).trans right)))

/-- Статус, присутствующий только с одной стороны или заменённый другим,
всегда прослеживается до конкретной записи. -/
theorem differing_origin [DecidableEq P] (base : Book String P) (left right : List (Ban P))
    (cut seen : Moment) (l : project base left cut seen = .ok first)
    (r : project base right cut seen = .ok second) (id : String) (s : Status)
    (present : first.assessments.lookup id = some s) (different : second.assessments.lookup id ≠ some s) :
    ∃ a ∈ left, a ∉ right ∧ cut.before a.issued = false ∧ a.id = id ∧
      ∃ effect, a.assess base cut seen = .ok effect ∧ effect.status = s := by
  obtain ⟨a,member,issued,e,key,ok,st⟩ := (project_lookup base left cut seen l id s).mp present
  refine ⟨a,member,fun mem => different ?_,issued,key,e,ok,st⟩
  exact (project_lookup base right cut seen r id s).mpr ⟨a,mem,issued,e,key,ok,st⟩

theorem no_differences_of_same_issued [DecidableEq P] (base : Book String P) (left right : List (Ban P))
    (cut seen : Moment) (l : project base left cut seen = .ok first)
    (r : project base right cut seen = .ok second)
    (same : ∀ a : Ban P, cut.before a.issued = false → (a ∈ left ↔ a ∈ right)) :
    differences first second = [] :=
  (differences_empty ..).mpr (fun id => lookup_agrees base left right cut seen l r id (fun a _ => same a))

end Obligations.Audit.PublicActRegister
