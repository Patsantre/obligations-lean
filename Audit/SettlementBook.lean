import Audit.SettlementSeries

namespace Obligations.Audit.SettlementBook
open Consistency Composition SettlementPaths SettlementReview SettlementSeries

/-- Реконструкция для отдельных требований с явно назначенными платежами.
Номер документа общий для всех требований. -/
structure Entry (I : Type) where
  claim : I
  receipt : Receipt
  deriving DecidableEq

variable {I : Type} [DecidableEq I]

def Consistent (ps : List (Entry I)) :=
  ∀ p ∈ ps, ∀ q ∈ ps, p.receipt.id = q.receipt.id → p = q

def check (ps : List (Entry I)) := ps.all fun p =>
  ps.all fun q => decide (p.receipt.id = q.receipt.id → p = q)

theorem check_iff (ps : List (Entry I)) : check ps = true ↔ Consistent ps := by
  simp only [check,Consistent,List.all_eq_true,decide_eq_true_eq]

def docs (ps : List (Entry I)) (i : I) :=
  (ps.filter fun p => decide (p.claim = i)).map Entry.receipt

def cash (ps : List (Entry I)) (i : I) := total (docs ps i)
def bank (ps : List (Entry I)) := total (ps.map Entry.receipt)

theorem member (ps : List (Entry I)) (i : I) (r : Receipt) :
    r ∈ docs ps i ↔ (⟨i,r⟩ : Entry I) ∈ ps := by
  simp only [docs,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,s⟩,⟨h,rfl⟩,rfl⟩; exact h
  · exact fun h => ⟨⟨i,r⟩,⟨h,rfl⟩,rfl⟩

theorem localDocs (ps : List (Entry I)) (h : Consistent ps) (i : I) :
    coherent (docs ps i) := by
  intro p hp q hq e
  exact congrArg (fun x => x.receipt.cash) (h _ ((member ..).mp hp) _ ((member ..).mp hq) e)

def sum (f : I → Nat) : List I → Nat
  | [] => 0
  | i :: is => f i + sum f is

def Roster (is : List I) := ∀ j, sum (fun i => if j = i then 1 else 0) is = 1

theorem add (is : List I) (j : I) (n : Nat) (f : I → Nat) :
    sum (fun i => f i + if j = i then n else 0) is =
      sum f is + n * sum (fun i => if j = i then 1 else 0) is := by
  induction is with
  | nil => simp [sum]
  | cons i is ih =>
    rw [sum,ih,sum,sum,Nat.mul_add]
    by_cases h : j = i <;> simp only [h,if_true,if_false,Nat.mul_one,Nat.mul_zero] <;> omega

def increment (p : Entry I) (ps : List (Entry I)) :=
  if (ps.map Entry.receipt).any (fun q => q.id == p.receipt.id) then 0 else p.receipt.cash

theorem update (p : Entry I) (ps : List (Entry I)) (ok : Consistent (p :: ps)) :
    cash (p :: ps) = fun i => cash ps i + if p.claim = i then increment p ps else 0 := by
  funext i
  by_cases same : p.claim = i
  · subst i
    have seen : (docs ps p.claim).any (fun q => q.id == p.receipt.id) = true ↔
        (ps.map Entry.receipt).any (fun q => q.id == p.receipt.id) = true := by
      rw [List.any_eq_true,List.any_eq_true]
      constructor
      · rintro ⟨q,h,e⟩
        exact ⟨q,List.mem_map.mpr ⟨_,(member ..).mp h,rfl⟩,e⟩
      · rintro ⟨q,h,e⟩
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        have eq := ok t (.tail _ ht) p (.head _) (by simpa using e)
        subst t
        exact ⟨p.receipt,(member ..).mpr ht,e⟩
    have head : docs (p :: ps) p.claim = p.receipt :: docs ps p.claim := by
      simp [docs]
    simp only [cash,head,total,seen,increment,if_true]
  · simp [cash,docs,same]

theorem conservation (is : List I) (roster : Roster is) (ps : List (Entry I))
    (ok : Consistent ps) : sum (cash ps) is = bank ps := by
  induction ps with
  | nil =>
    clear roster
    induction is with
    | nil => rfl
    | cons i is ih => rw [sum,ih]; rfl
  | cons p ps ih =>
    rw [update p ps ok,add,roster,Nat.mul_one,ih (fun x hx y hy => ok x (.tail _ hx) y (.tail _ hy))]
    rfl

/-- Если размер открыт, платёж виден в выписке, но его судьба не определена. -/
def pending (n : Option Nat) (paid : Nat) := if n.isNone then paid else 0
def amount (o : Ledger) (k : Field) := (o k).getD 0

def accounted (n : Option Nat) (paid : Nat) (o : Ledger) :=
  amount o .credited + amount o .excess + pending n paid

theorem balance (n : Option Nat) (paid : Nat) :
    accounted n paid (ledger n paid) = paid := by
  cases n with
  | none => simp [accounted,amount,pending,ledger,openLedger]
  | some d =>
    simp [accounted,amount,pending,ledger,result]
    omega

variable (rs : I → SettlementReview.Record) (is : List I) (ps : List (Entry I)) (n : I → Option Nat)

abbrev Results := (i : I) → RegistryModel.Result (applications (rs i) (cash ps i) (n i))

def parts (i : I) : Family.Part Unit Unit (Results rs ps n) :=
  Family.part (assessmentModel (rs i) (cash ps i) (n i)) Projection.identity (fun out => out i)

def domain (a : Date) := ∀ i, Valid (basis (rs i)) a

def possible (_ : Date) (out : Results rs ps n) :=
  Consistent ps ∧ sum (fun i => accounted (n i) (cash ps i) (out i).1) is = bank ps

def model := Family.model (parts rs ps n) (domain rs) (possible rs is ps n)

theorem exactLedger (r : SettlementReview.Record) (paid : Nat) (choice : Option Nat)
    (a : Date) (out) (w : Witness (assessmentModel r paid choice) a out) :
    out.1 = ledger choice paid := by
  cases choice with
  | none => exact funext (w.1.2.2 rfl)
  | some d =>
    exact unique (basis r) d paid a out.1
      ((RegistryModel.witness_iff _ (Valid (basis r)) a _).mp ⟨out.2,w.1.1,w.2⟩)

theorem assemble (roster : Roster is) (a : Date) (out : Results rs ps n) :
    Witness (model rs is ps n) a out ↔ Consistent ps ∧
      ∀ i, Witness (assessmentModel (rs i) (cash ps i) (n i)) a (out i) := by
  rw [model,Family.witness_iff]
  constructor
  · exact fun h => ⟨h.1.1,fun i => h.2 i trivial⟩
  · rintro ⟨ok,w⟩
    refine ⟨⟨ok,?_⟩,fun i _ => w i⟩
    have eq : (fun i => accounted (n i) (cash ps i) (out i).1) = cash ps := by
      funext i
      rw [exactLedger _ _ _ _ _ (w i),balance]
    rw [eq,conservation is roster ps ok]

/-- Суммы выбираются до получения выписки. Конфликт номера документа
не исключён из области допустимых дат и обнаруживается в самом исходе. -/
theorem joint (roster : Roster is) (a : Date) (ok : domain rs a) :
    ∃ choice : I → Option Nat, (∀ i, choice i = none ↔ missing (rs i) = true) ∧
      ∀ book : List (Entry I), JointlyRealizable (model rs is book choice) ↔
        check book = true := by
  obtain ⟨choice,proof⟩ := Classical.axiomOfChoice fun i => uniform (rs i) 0 a (ok i)
  refine ⟨choice,fun i => (proof i).2,?_⟩
  intro book
  rw [check_iff]
  constructor
  · intro joint
    obtain ⟨o,w⟩ := joint a ok
    exact ((assemble rs is book choice roster a o).mp w).1
  · intro clean t good
    have each (i : I) := (payment_independent (rs i) 0 a (ok i) (choice i) (cash book i)).mp
      (proof i).1 t (good i)
    obtain ⟨out,w⟩ := Classical.axiomOfChoice each
    exact ⟨out,(assemble rs is book choice roster t out).mpr ⟨clean,w⟩⟩

theorem covers (roster : Roster is) (j : I) : j ∈ is := by
  have zero (xs : List I) (absent : j ∉ xs) :
      sum (fun i => if j = i then 1 else 0) xs = 0 := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.mem_cons,not_or] at absent
      simp [sum,absent.1,ih absent.2]
  exact Classical.byContradiction fun h => by
    have e := (zero is h).symm.trans (roster j)
    contradiction

def allowed (r : SettlementReview.Record) : Option Nat → Bool
  | none => missing r
  | some d => fits r d

def audit (a : Date) :=
  check ps && is.all fun i => eligible (rs i) a && allowed (rs i) (n i)

theorem one (r : SettlementReview.Record) (d : Option Nat) (paid : Nat)
    (a : Date) (ok : Valid (basis r) a) :
    allowed r d = true ↔ ∃ out, Witness (assessmentModel r paid d) a out := by
  constructor
  · intro test
    have joint : JointlyRealizable (assessmentModel r paid d) := by
      cases d with
      | none => exact (open_iff _ _ _ ok).mpr test
      | some v => exact (assessed_iff _ _ _ _ ok).mpr test
    exact joint a ok
  · rintro ⟨out,⟨p,h,_⟩,rules⟩
    cases d with
    | none =>
      obtain ⟨x,_,w,e⟩ := RegistryModel.projection (applications r paid none)
        (Valid (basis r)) a out ⟨p,rules⟩ .basis rfl
      have v : (basis r).value x = none := (e .opening _ rfl).symm.trans h
      exact gap_of_none r a x w v
    | some d =>
      obtain ⟨x,_,w,e⟩ := RegistryModel.projection (uses (basis r) d paid)
        (Valid (basis r)) a out ⟨p,rules⟩ .basis trivial
      exact (fits_iff r d a ok).mpr ⟨x,w,(e .opening _ rfl).symm.trans h⟩

theorem audit_iff (roster : Roster is) (a : Date) :
    audit rs is ps n a = true ↔ domain rs a ∧ ∃ out, Witness (model rs is ps n) a out := by
  simp only [audit,Bool.and_eq_true,check_iff,List.all_eq_true,eligible_iff]
  constructor
  · rintro ⟨clean,each⟩
    have info (i : I) := each i (covers is roster i)
    obtain ⟨out,w⟩ := Classical.axiomOfChoice fun i =>
      (one (rs i) (n i) (cash ps i) a (info i).1).mp (info i).2
    exact ⟨fun i => (info i).1,out,(assemble rs is ps n roster a out).mpr ⟨clean,w⟩⟩
  · rintro ⟨ok,out,w⟩
    obtain ⟨clean,each⟩ := (assemble rs is ps n roster a out).mp w
    exact ⟨clean,fun i _ => ⟨ok i,(one _ _ _ _ (ok i)).mpr ⟨_,each i⟩⟩⟩

/-- Можно сохранить любое полное решение по каждому основанию сразу
во всех согласованных выписках на этом срезе. -/
theorem retain (roster : Roster is) (a : Date) (ok : domain rs a)
    (x : ∀ i, Answer (rs i))
    (w : ∀ i, let b := basis (rs i)
      Witness (Paragraphs.instanceAt b.number b.args).model (atCut b a) (x i)) :
    let choice := fun i => (basis (rs i)).value (x i)
    ∀ book : List (Entry I), Consistent book →
      ∃ out, Witness (model rs is book choice) a out ∧
        ∀ i, original (rs i) (cash book i) (choice i) (out i) = some (x i) ∧
          (out i).1 = ledger (choice i) (cash book i) := by
  intro choice book clean
  obtain ⟨out,h⟩ := Classical.axiomOfChoice fun i =>
    snapshot (rs i) a (ok i) (x i) (w i) (cash book i)
  exact ⟨out,(assemble rs is book choice roster a out).mpr ⟨clean,fun i => (h i).1⟩,
    fun i => (h i).2⟩

end Obligations.Audit.SettlementBook
