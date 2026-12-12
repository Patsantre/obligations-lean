import Audit.EstateRules
import Audit.FiniteOutcomes

namespace Obligations.Audit.EstateBook
open Consistency ClaimTransfer PluralObligation SoleHeirIdentity
open Surety (Moment)

structure Case (n : Nat) (P Item : Type) where
  death : Death.Event P
  main : Death.Bond P
  book : Discharge.Book String P
  estate : Death.Estate P Item
  other : Fin n → Death.Bond P
  /-- Установлено, в погашение какого долга зачислена каждая операция. -/
  attributed : String → Option (Fin n)

private def collect {E : Type} : (n : Nat) → (Fin n → Except E Nat) → Except E (Fin n → Nat)
  | 0,_ => .ok Fin.elim0
  | k+1,read => do
    let x ← read 0
    let xs ← collect k (fun i => read i.succ)
    return Fin.cases x xs

private theorem collected {read : Fin n → Except E Nat} {xs : Fin n → Nat}
    (ok : collect n read = .ok xs) : ∀ i, read i = .ok (xs i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    cases h : read 0 <;> simp [collect,h,bind,Except.bind] at ok
    cases t : collect k (fun j => read j.succ) <;> simp [t,pure,Except.pure] at ok
    subst xs
    exact Fin.cases h (ih t)

/-- Из каждого остатка вычитается только сумма, зачисленная по его адресу.
Превышение остатка или отсутствие адресата оставляет расчёт открытым. -/
def post (attributed : String → Option (Fin n)) (xs : Fin n → Nat) :
    List (Entry String (P × Nat)) → Except Death.Issue (Fin n → Nat)
  | [] => .ok xs
  | row :: tail => do
    let some i := attributed row.id | throw .scope
    if row.event.2 > xs i then throw (.debt .wrongPayment)
    post attributed (fun j => if j = i then xs i - row.event.2 else xs j) tail

private theorem fold_total (rows : List (Entry String (P × Nat))) (start : Nat) :
    rows.foldl (fun n row => n + row.event.2) start =
      start + rows.foldl (fun n row => n + row.event.2) 0 := by
  induction rows generalizing start with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl,Nat.zero_add]
    rw [ih (start + r.event.2),ih r.event.2,Nat.add_assoc]

theorem posting_conserves (f : String → Option (Fin n)) (xs ys : Fin n → Nat)
    (rows : List (Entry String (P × Nat))) (ok : post f xs rows = .ok ys) :
    sumMembers n ys + rows.foldl (fun n row => n + row.event.2) 0 = sumMembers n xs := by
  induction rows generalizing xs with
  | nil => cases ok; simp
  | cons row tail ih =>
    cases addr : f row.id <;> simp [post,addr,throw,MonadExceptOf.throw] at ok
    rename_i i
    split at ok <;> try contradiction
    have rest := ih _ ok
    have step := RecourseAllocation.replaced_sum i xs (xs i - row.event.2)
    simp only [List.foldl,Nat.zero_add]
    rw [fold_total tail row.event.2]
    omega

def paidTo (f : String → Option (Fin n)) (j : Fin n) : List (Entry String (P × Nat)) → Nat
  | [] => 0
  | row :: tail => (if f row.id = some j then row.event.2 else 0) + paidTo f j tail

theorem posting_by_debt (f : String → Option (Fin n)) (xs ys : Fin n → Nat)
    (rows : List (Entry String (P × Nat))) (ok : post f xs rows = .ok ys) (j : Fin n) :
    ys j + paidTo f j rows = xs j := by
  induction rows generalizing xs with
  | nil => cases ok; rfl
  | cons row tail ih =>
    cases addr : f row.id <;> simp [post,addr,throw,MonadExceptOf.throw] at ok
    rename_i i
    split at ok <;> try contradiction
    have rest := ih _ ok
    by_cases same : j = i
    · subst j
      simp [paidTo,addr] at rest ⊢
      omega
    · simpa [paidTo,addr,same,Ne.symm same] using rest

def allInBook [DecidableEq P] (c : Case n P Item) : Prop :=
  (∀ i, (c.other i).key.debtor = c.main.key.debtor ∧ (c.other i).key.creditor ≠ c.main.key.creditor) ∧
  (∀ i j, (c.other i).key = (c.other j).key → i = j) ∧
  c.book.duties.all (fun d => decide (d.target.debtor = c.main.key.debtor →
    d.target = c.main.key ∨ ¬ ∀ i, (c.other i).key ≠ d.target)) = true

instance [DecidableEq P] (c : Case n P Item) : Decidable (allInBook c) := by
  unfold allInBook; infer_instance

structure Snapshot (n : Nat) where
  budget : EstateBudget
  opening : Fin n → Nat
  remaining : Fin n → Nat

def snapshot [DecidableEq P] (c : Case n P Item) (cut known : Moment) : Except Death.Issue (Snapshot n) := do
  let budget ← estateBudget c.death c.main c.book c.estate cut known
  if budget.value < budget.alreadyUsed then throw (.debt .capacity)
  if ¬ allInBook c then throw .scope
  let initial ← collect n (fun i => c.death.opening (c.other i) .debtor c.book cut known)
  let rows ← estateRows c.death c.main.key.creditor c.estate cut
  let left ← post c.attributed initial rows
  return ⟨budget,initial,left⟩

theorem snapshot_facts [DecidableEq P] (c : Case n P Item) (cut known : Moment) (s : Snapshot n)
    (ok : snapshot c cut known = .ok s) :
    estateBudget c.death c.main c.book c.estate cut known = .ok s.budget ∧
    s.budget.alreadyUsed ≤ s.budget.value ∧
    (∀ i, c.death.opening (c.other i) .debtor c.book cut known = .ok (s.opening i)) ∧
    sumMembers n s.remaining + s.budget.alreadyUsed = sumMembers n s.opening ∧
    ∃ rows, estateRows c.death c.main.key.creditor c.estate cut = .ok rows ∧
      ∀ j, s.remaining j + paidTo c.attributed j rows = s.opening j := by
  unfold snapshot at ok
  cases b : estateBudget c.death c.main c.book c.estate cut known with
  | error err => simp [b,bind,Except.bind] at ok
  | ok bud =>
    simp [b,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases init : collect n (fun i => c.death.opening (c.other i) .debtor c.book cut known) <;> simp [init] at ok
    cases rows : estateRows c.death c.main.key.creditor c.estate cut <;> simp [rows] at ok
    rename_i xs rs
    cases final : post c.attributed xs rs <;> simp [final] at ok
    subst s
    have used := (budget_facts _ _ _ _ _ _ _ b).2.1
    simp [otherUsed,rows,Except.map] at used
    refine ⟨rfl,by dsimp; omega,collected init,?_,rs,rfl,posting_by_debt _ _ _ _ final⟩
    exact used ▸ posting_conserves c.attributed xs _ rs final

/-- Подстановка вычисленных остатков в модель правил производится на том
же срезе. Оба ограничения для каждого требования имеют один общий исход. -/
def assessmentAt (c : Case n P Item) (cut known : Moment) (s : Snapshot n) :
    Assessment (EstateRules.File n P Item) Unit :=
  ⟨⟨c.death,c.main,c.book,c.estate,fun _ _ => s.remaining⟩,cut,known,()⟩

theorem ledger_rules_joint [DecidableEq P] (c : Case n P Item) (cut known : Moment) (s : Snapshot n)
    (ok : snapshot c cut known = .ok s) (gap) :
    ∃ amounts, Composition.Witness (EstateRules.model EstateRules.budgetRules gap) (assessmentAt c cut known s) amounts ∧
      (∀ i, amounts i ≤ EstateCompetition.claims s.budget s.remaining i) ∧
      sumMembers (n+1) amounts = EstateCompetition.distributed s.budget s.remaining := by
  obtain ⟨b,within,_,_⟩ := snapshot_facts c cut known s ok
  obtain ⟨amounts,w⟩ := EstateRules.budget_rules_joint gap (assessmentAt c cut known s) ⟨s.budget,b,within⟩
  obtain ⟨bud,read,_,p,h⟩ := w.1
  change estateBudget c.death c.main c.book c.estate cut known = _ at read
  cases Except.ok.inj (read.symm.trans b)
  exact ⟨amounts,w,(EstateCompetition.amounts_joint_iff _ _ _).mp ⟨p,h⟩⟩

/-- Две доказательно возможные версии назначения одних и тех же
проводок. Суммарный остаток и интервал по долгу кредитора-наследника
совпадают, даже когда остаток конкретного другого долга различается. -/
theorem attribution_invariants [DecidableEq P] (c : Case n P Item) (cut known : Moment)
    (f g : String → Option (Fin n)) (s t : Snapshot n)
    (first : snapshot {c with attributed := f} cut known = .ok s)
    (second : snapshot {c with attributed := g} cut known = .ok t) :
    s.budget = t.budget ∧ s.opening = t.opening ∧
    sumMembers n s.remaining = sumMembers n t.remaining ∧
    EstateCompetition.distributed s.budget s.remaining = EstateCompetition.distributed t.budget t.remaining ∧
    EstateCompetition.budgetRange s.budget s.remaining = EstateCompetition.budgetRange t.budget t.remaining ∧
    ∃ rows, estateRows c.death c.main.key.creditor c.estate cut = .ok rows ∧
      ∀ j, s.remaining j = t.remaining j ↔ paidTo f j rows = paidTo g j rows := by
  obtain ⟨b,_,os,ss,rows,hr,ps⟩ := snapshot_facts _ _ _ _ first
  obtain ⟨b',_,ot,st,rows',hr',pt⟩ := snapshot_facts _ _ _ _ second
  have same := Except.ok.inj (b.symm.trans b')
  have opening : s.opening = t.opening := funext (fun j => Except.ok.inj ((os j).symm.trans (ot j)))
  have total : sumMembers n s.remaining = sumMembers n t.remaining := by
    rw [same,opening] at ss
    omega
  have dist : EstateCompetition.distributed s.budget s.remaining = EstateCompetition.distributed t.budget t.remaining := by
    change min _ (s.budget.outstanding + sumMembers n s.remaining) = min _ (t.budget.outstanding + sumMembers n t.remaining)
    rw [same,total]
  have range := dist
  rw [same] at range
  cases Except.ok.inj (hr.symm.trans hr')
  refine ⟨same,opening,total,dist,?_,rows,hr,?_⟩
  · simp only [EstateCompetition.budgetRange,same,range,total]
  · intro j
    have left := ps j
    have right := pt j
    rw [opening] at left
    change s.remaining j + paidTo f j rows = _ at left
    change t.remaining j + paidTo g j rows = _ at right
    omega

/-- Когда нужен один и тот же план распределения при двух версиях
назначения, по каждому долгу доступен меньший из двух остатков. -/
theorem shared_distribution_iff (s t : Snapshot n)
    (same : EstateCompetition.distributed s.budget s.remaining = EstateCompetition.distributed t.budget t.remaining) :
    let a := EstateCompetition.claims s.budget s.remaining
    let b := EstateCompetition.claims t.budget t.remaining
    (∃ p : EstateCompetition.Distribution s.budget s.remaining,
      ∃ q : EstateCompetition.Distribution t.budget t.remaining, p.amount 0 = q.amount 0) ↔
      EstateCompetition.distributed s.budget s.remaining ≤ sumMembers (n+1) (fun j => min (a j) (b j)) := by
  intro a b
  constructor
  · rintro ⟨p,q,eq⟩
    rw [← p.rows 0]
    apply RecourseAllocation.sum_le
    intro j
    have one := (p.cell_bounds 0 j).2.1
    have two := (q.cell_bounds 0 j).2.1
    rw [← eq] at two
    change p.amount 0 j ≤ a j at one
    change p.amount 0 j ≤ b j at two
    omega
  · intro room
    obtain ⟨x,left,total,each,_⟩ := RecourseAllocation.split_capacity _ _ room
    have bound (j) : x j ≤ a j ∧ x j ≤ b j := by
      have h := each j
      change x j + left j = min (a j) (b j) at h
      omega
    obtain ⟨p,hp⟩ := (EstateCompetition.amounts_joint_iff _ _ x).mpr ⟨fun j => (bound j).1,total⟩
    obtain ⟨q,hq⟩ := (EstateCompetition.amounts_joint_iff _ _ x).mpr ⟨fun j => (bound j).2,total.trans same⟩
    exact ⟨p,q,hp.trans hq.symm⟩

private def capFor (s : Snapshot n) := EstateCompetition.claims s.budget s.remaining
private def totalFor (s : Snapshot n) := EstateCompetition.distributed s.budget s.remaining

/-- Предел для одного требования при всех перечисленных версиях назначения. -/
def sharedCap (first : Snapshot n) (rest : List (Snapshot n)) (j : Fin (n+1)) : Nat :=
  rest.foldr (fun s bound => min (capFor s j) bound) (capFor first j)

private theorem sharedCap_spec (first : Snapshot n) (rest : List (Snapshot n)) (j : Fin (n+1)) (v : Nat) :
    v ≤ sharedCap first rest j ↔ ∀ s ∈ first :: rest, v ≤ capFor s j := by
  induction rest with
  | nil => simp [sharedCap]
  | cons s rest ih =>
    change v ≤ min _ (sharedCap first rest j) ↔ _
    constructor
    · intro bound t mem
      have tail := ih.mp (Nat.le_trans bound (Nat.min_le_right ..))
      rcases List.mem_cons.mp mem with rfl | mem
      · exact tail _ (.head _)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact Nat.le_trans bound (Nat.min_le_left ..)
        · exact tail _ (.tail _ mem)
    · intro all
      have head := all s (.tail _ (.head _))
      have tail := ih.mpr (fun t mem => all t (by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .head _
        · exact .tail _ (.tail _ mem)))
      omega

def CommonPlan (versions : List (Snapshot n)) : Prop :=
  ∃ x : Fin (n+1) → Nat, ∀ s ∈ versions,
    ∃ p : EstateCompetition.Distribution s.budget s.remaining, p.amount 0 = x

theorem common_plan_iff (first : Snapshot n) (rest : List (Snapshot n)) :
    CommonPlan (first :: rest) ↔
      (∀ s ∈ rest, totalFor s = totalFor first) ∧
      totalFor first ≤ sumMembers (n+1) (sharedCap first rest) := by
  constructor
  · rintro ⟨x,all⟩
    have facts (s) (mem : s ∈ first :: rest) := (EstateCompetition.amounts_joint_iff ..).mp (all s mem)
    have total := (facts first (.head _)).2
    refine ⟨fun s mem => (facts s (.tail _ mem)).2.symm.trans total,?_⟩
    change EstateCompetition.distributed first.budget first.remaining ≤ _
    rw [← total]
    exact RecourseAllocation.sum_le _ _ (fun j => (sharedCap_spec first rest j _).mpr
      (fun s mem => (facts s mem).1 j))
  · rintro ⟨totals,room⟩
    obtain ⟨x,left,spent,each,_⟩ := RecourseAllocation.split_capacity _ _ room
    refine ⟨x,fun s mem => (EstateCompetition.amounts_joint_iff ..).mpr ⟨?_,?_⟩⟩
    · intro j
      have cap := each j
      exact (sharedCap_spec first rest j _).mp (by omega : x j ≤ sharedCap first rest j) s mem
    · rcases List.mem_cons.mp mem with rfl | tail
      · exact spent
      · exact spent.trans (totals s tail).symm

/-- Любая ошибка чтения заявленной версии возвращается вызывающему.
Отрицательный ответ означает несовместимость успешно прочитанных версий. -/
def readVersions [DecidableEq P] (c : Case n P Item) (cut known : Moment) :
    List (String → Option (Fin n)) → Except Death.Issue (List (Snapshot n))
  | [] => .ok []
  | f :: fs => do
    let s ← snapshot {c with attributed := f} cut known
    let rest ← readVersions c cut known fs
    return s :: rest

private theorem versions_mem [DecidableEq P] (c : Case n P Item) (cut known : Moment)
    (fs : List (String → Option (Fin n))) (ss : List (Snapshot n))
    (read : readVersions c cut known fs = .ok ss) :
    ∀ x, x ∈ ss ↔ ∃ f ∈ fs, snapshot {c with attributed := f} cut known = .ok x := by
  induction fs generalizing ss with
  | nil => cases read; simp
  | cons f fs ih =>
    cases h : snapshot {c with attributed := f} cut known <;>
      simp [readVersions,h,bind,Except.bind] at read
    cases t : readVersions c cut known fs <;> simp [t,pure,Except.pure] at read
    subst ss
    intro x
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | later)
      · exact ⟨f,Or.inl rfl,h⟩
      · obtain ⟨g,mem,ok⟩ := (ih _ t x).mp later
        exact ⟨g,Or.inr mem,ok⟩
    · rintro ⟨g,rfl | mem,ok⟩
      · exact Or.inl (Except.ok.inj (ok.symm.trans h))
      · exact Or.inr ((ih _ t x).mpr ⟨g,mem,ok⟩)

def checkPlans [DecidableEq P] (c : Case n P Item) (cut known : Moment)
    (first : String → Option (Fin n)) (rest : List (String → Option (Fin n))) : Except Death.Issue Bool := do
  let s ← snapshot {c with attributed := first} cut known
  let ss ← readVersions c cut known rest
  return ss.all (fun t => totalFor t == totalFor s) &&
    decide (totalFor s ≤ sumMembers (n+1) (sharedCap s ss))

theorem checkPlans_exact [DecidableEq P] (c : Case n P Item) (cut known : Moment)
    (first : String → Option (Fin n)) (rest : List (String → Option (Fin n)))
    (base : Snapshot n) (ss : List (Snapshot n))
    (read : snapshot {c with attributed := first} cut known = .ok base)
    (reads : readVersions c cut known rest = .ok ss) :
    checkPlans c cut known first rest = .ok true ↔
      ∃ x : Fin (n+1) → Nat, ∀ f ∈ first :: rest, ∀ s,
        snapshot {c with attributed := f} cut known = .ok s →
          ∃ p : EstateCompetition.Distribution s.budget s.remaining, p.amount 0 = x := by
  have cmp : checkPlans c cut known first rest = .ok true ↔ CommonPlan (base :: ss) := by
    rw [common_plan_iff]
    simp [checkPlans,read,reads,bind,Except.bind,pure,Except.pure,List.all_eq_true]
  rw [cmp]
  have members := versions_mem c cut known (first :: rest) (base :: ss)
    (by simp [readVersions,read,reads,bind,Except.bind,pure,Except.pure])
  constructor
  · rintro ⟨x,all⟩
    exact ⟨x,fun f mem s h => all s ((members s).mpr ⟨f,mem,h⟩)⟩
  · rintro ⟨x,all⟩
    refine ⟨x,fun s mem => ?_⟩
    obtain ⟨f,inside,ok⟩ := (members s).mp mem
    exact all f inside s ok

abbrev Attribution (n : Nat) := String → Option (Fin n)

private def assign (id : String) (i : Fin n) (prior : Attribution n) : Attribution n :=
  fun key => if key = id then some i else prior key

/-- Версии строятся только для идентификаторов на выбранном срезе. Одна
проводка целиком относится к одному из указанных для неё долгов. -/
def enumerate (allowed : String → List (Fin n)) : List String → List (Attribution n)
  | [] => [fun _ => none]
  | id :: ids => (allowed id).bind (fun i => (enumerate allowed ids).map (assign id i))

def Supported (allowed : String → List (Fin n)) (ids : List String) (f : Attribution n) : Prop :=
  ∀ id ∈ ids, ∃ i ∈ allowed id, f id = some i

theorem enumerate_sound (allowed : String → List (Fin n)) (ids : List String) (g : Attribution n)
    (mem : g ∈ enumerate allowed ids) : Supported allowed ids g := by
  induction ids generalizing g with
  | nil => simp [Supported]
  | cons id ids ih =>
    obtain ⟨i,ok,rest⟩ := (Composition.member_bind ..).mp mem
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp rest
    intro key inside
    by_cases same : key = id
    · subst key; exact ⟨i,ok,by simp [assign]⟩
    · have tail := (List.mem_cons.mp inside).resolve_left same
      simpa [assign,same] using ih f h key tail

theorem enumerate_complete (allowed : String → List (Fin n)) (ids : List String) (f : Attribution n)
    (valid : Supported allowed ids f) :
    ∃ g ∈ enumerate allowed ids, ∀ id ∈ ids, g id = f id := by
  induction ids with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons id ids ih =>
    obtain ⟨i,ok,hi⟩ := valid id (.head _)
    obtain ⟨g,found,agree⟩ := ih (fun key mem => valid key (.tail _ mem))
    refine ⟨assign id i g,(Composition.member_bind ..).mpr ⟨i,ok,List.mem_map.mpr ⟨g,found,rfl⟩⟩,?_⟩
    intro key mem
    by_cases same : key = id
    · subst key; simp [assign,hi]
    · simpa [assign,same] using agree key ((List.mem_cons.mp mem).resolve_left same)

private theorem post_agrees (f g : Attribution n) (xs : Fin n → Nat) (rs : List (Entry String (P × Nat)))
    (agree : ∀ id ∈ rs.map Entry.id, f id = g id) : post f xs rs = post g xs rs := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    have head := agree r.id (.head _)
    have tail := fun id mem => agree id (.tail _ mem)
    have step (x : Fin n → Nat) := ih x tail
    cases h : g r.id <;> simp [post,head,h,step]

private theorem snapshot_agrees [DecidableEq P] (c : Case n P Item) (cut known : Moment)
    (rs : List (Entry String (P × Nat))) (rows : estateRows c.death c.main.key.creditor c.estate cut = .ok rs)
    (f g : Attribution n) (agree : ∀ id ∈ rs.map Entry.id, f id = g id) :
    snapshot {c with attributed := f} cut known = snapshot {c with attributed := g} cut known := by
  unfold snapshot
  dsimp only
  rw [rows]
  simp only [bind,Except.bind]
  have posts (x : Fin n → Nat) := post_agrees f g x rs agree
  simp only [posts]
  rfl

/-- Ошибка нормализации выписки относится ко всему срезу. Для каждой
версии назначения сохраняется её собственный результат, включая ошибки. -/
def outcomes [DecidableEq P] (c : Case n P Item) (cut known : Moment) (allowed : String → List (Fin n)) := do
  let rs ← estateRows c.death c.main.key.creditor c.estate cut
  return (enumerate allowed (rs.map Entry.id)).map (fun f => snapshot {c with attributed := f} cut known)

theorem outcomes_exact [DecidableEq P] (c : Case n P Item) (cut known : Moment)
    (allowed : String → List (Fin n)) (rs : List (Entry String (P × Nat)))
    (rows : estateRows c.death c.main.key.creditor c.estate cut = .ok rs)
    (results : List (Except Death.Issue (Snapshot n))) (read : outcomes c cut known allowed = .ok results)
    (result : Except Death.Issue (Snapshot n)) :
    result ∈ results ↔ ∃ f, Supported allowed (rs.map Entry.id) f ∧
      snapshot {c with attributed := f} cut known = result := by
  simp [outcomes,rows,bind,Except.bind,pure,Except.pure] at read
  subst results
  rw [List.mem_map]
  constructor
  · rintro ⟨g,mem,h⟩
    exact ⟨g,enumerate_sound _ _ _ mem,h⟩
  · rintro ⟨f,h,eq⟩
    obtain ⟨g,mem,agree⟩ := enumerate_complete _ _ _ h
    exact ⟨g,mem,(snapshot_agrees c cut known rs rows g f agree).trans eq⟩

private def t (day : Nat) : Moment := ⟨day,0⟩
private def key (id who : String) : Death.Key String := ⟨id,"цена","должник",who⟩
private def duty (k : Death.Key String) (face paid : Nat) : Discharge.Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t 5)
  ⟨{schedule := ⟨ref,t 1,face,[⟨t 5,face⟩],[⟨t 8,paid⟩],t 40⟩},true⟩
private def bond (k : Death.Key String) : Death.Bond String :=
  ⟨k,.debtor,.decided false (t 1),.decided false (t 1)⟩
private def exampleCase : Case 1 String String :=
  let a := key "первый договор" "наследник"
  let b := key "второй договор" "банк"
  let row : Entry String (String × Nat) := ⟨"наследство","платёж банку",t 16,("наследник",20)⟩
  ⟨⟨"наследство","должник",t 12,.decided true (t 12)⟩,bond a,
    {duties := [duty a 100 30,duty b 50 10]},
    {identified := .decided true (t 14),heirs := [⟨"наследник",.decided true (t 14),some 100⟩],
     otherEstatePayments := [row,row]},fun _ => bond b,fun id => if id = row.id then some 0 else none⟩

theorem two_contracts_example :
    let totals := fun (s : Snapshot 1) => (s.budget.outstanding,s.budget.alreadyUsed,s.opening 0,s.remaining 0)
    (snapshot exampleCase (t 15) (t 17)).map totals = .ok (70,0,40,40) ∧
    (snapshot exampleCase (t 16) (t 17)).map totals = .ok (70,20,40,20) ∧
    (snapshot {exampleCase with attributed := fun _ => none} (t 16) (t 17)).map totals = .error .scope := by
  exact ⟨rfl,rfl,rfl⟩

def twoBankDebts (value : Nat) (which : Fin 2) : Case 2 String String :=
  let base := exampleCase
  let first := key "второй договор" "банк"
  let second := key "третий договор" "банк"
  {death := base.death, main := base.main,
   estate := {base.estate with heirs := [⟨"наследник",.decided true (t 14),some value⟩]},
   book := {base.book with duties := base.book.duties ++ [duty second 30 0]},
   other := fun j => if j = 0 then bond first else bond second,
   attributed := fun id => if id = "платёж банку" then some which else none}

private def bankSnapshot (value : Nat) (which : Fin 2) : Snapshot 2 :=
  ⟨⟨70,value,20⟩,fun i => if i = 0 then 40 else 30,
    fun j => (if j = 0 then 40 else 30) - (if j = which then 20 else 0)⟩

private def values (s : Snapshot 2) := (s.budget,s.opening 0,s.opening 1,s.remaining 0,s.remaining 1)

private theorem read_values {r : Except Death.Issue (Snapshot 2)} {s : Snapshot 2}
    (eq : r.map values = .ok (values s)) : r = .ok s := by
  cases r with
  | error err => contradiction
  | ok x =>
    cases x with
    | mk b o v =>
      cases s with
      | mk c u w =>
        simp [Except.map,values] at eq
        obtain ⟨rfl,o₀,o₁,v₀,v₁⟩ := eq
        have ext (x y : Fin 2 → Nat) (atZero : x 0 = y 0) (atOne : x 1 = y 1) : x = y := by
          funext i
          have h := i.isLt
          by_cases zero : i.val = 0
          · simpa only [show i = 0 from Fin.ext zero] using atZero
          · simpa only [show i = 1 from Fin.ext (by change i.val = 1; omega)] using atOne
        rw [ext o u o₀ o₁,ext v w v₀ v₁]

/-- Один платёж банку при двух договорах с ним. При пределе 100 возможен
общий план, а при пределе 140 полное распределение требует знания адресата. -/
theorem two_bank_debts_example :
    let read := fun cap i => snapshot (twoBankDebts cap i) (t 16) (t 17)
    let common := fun cap => ∃ p : EstateCompetition.Distribution (bankSnapshot cap 0).budget (bankSnapshot cap 0).remaining,
      ∃ q : EstateCompetition.Distribution (bankSnapshot cap 1).budget (bankSnapshot cap 1).remaining,
        p.amount 0 = q.amount 0
    (∀ i, read 100 i = .ok (bankSnapshot 100 i) ∧ read 140 i = .ok (bankSnapshot 140 i)) ∧
      common 100 ∧ ¬ common 140 := by
  intro read common
  constructor
  · intro i
    have choices : i = 0 ∨ i = 1 := by
      have h := i.isLt
      by_cases zero : i.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by change i.val = 1; omega))
    rcases choices with rfl | rfl <;> constructor <;> apply read_values <;> rfl
  · constructor
    · exact (shared_distribution_iff (bankSnapshot 100 0) (bankSnapshot 100 1) rfl).mpr (by decide)
    · intro h
      have bound := (shared_distribution_iff (bankSnapshot 140 0) (bankSnapshot 140 1) rfl).mp h
      exact (by decide : ¬ (120 ≤ 100)) bound

private def threeBankDebts : Case 3 String String :=
  let base := exampleCase
  let k := fun i : Fin 3 => key (if i = 0 then "банк А" else if i = 1 then "банк Б" else "банк В") "банк"
  {death := base.death, main := base.main,
   estate := {base.estate with heirs := [⟨"наследник",.decided true (t 14),some 110⟩]},
   book := {duties := [duty base.main.key 100 30,duty (k 0) 20 0,duty (k 1) 20 0,duty (k 2) 20 0]},
   other := fun j => bond (k j), attributed := fun _ => none}

/-- Платёж 20 мог погасить один из трёх долгов банку по 20. После него
распределяется 90. У двух версий есть общий план, у трёх его нет. -/
theorem three_attributions_example :
    let f := fun (i : Fin 3) (id : String) => if id = "платёж банку" then some i else none
    let run := checkPlans threeBankDebts (t 16) (t 17)
    run (f 0) [f 1] = .ok true ∧ run (f 1) [f 2] = .ok true ∧ run (f 0) [f 2] = .ok true ∧
      run (f 0) [f 1,f 2] = .ok false ∧ run (f 0) [fun _ => none] = .error .scope := by
  repeat' first | apply And.intro | rfl

/-- Две банковские проводки по 20 и два допустимых договора для каждой.
Совпадающие копии первой проводки дают только один выбор. Направление
обеих сумм на второй долг (остаток 30) возвращает ошибку превышения. -/
theorem generated_versions_example :
    let base := twoBankDebts 100 0
    let row : Entry String (String × Nat) := ⟨base.death.id,"ещё один платёж",t 17,("наследник",20)⟩
    let c := {base with estate := {base.estate with otherEstatePayments := row :: base.estate.otherEstatePayments}}
    let run := fun (day : Nat) (allowed : String → List (Fin 2)) =>
      (outcomes c (t day) (t 18) allowed).map
        (fun results => results.map (fun r => r.map (fun s => (s.remaining 0,s.remaining 1))))
    run 16 (fun _ => [0,1]) = .ok [.ok (20,30),.ok (40,10)] ∧
    run 17 (fun _ => [0,1]) = .ok [.ok (0,30),.ok (20,10),.ok (20,10),.error (.debt .wrongPayment)] ∧
    run 17 (fun id => if id = row.id then [] else [0,1]) = .ok [] := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.EstateBook
