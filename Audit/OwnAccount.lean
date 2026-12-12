import Audit.OwnRecords

namespace Obligations.Audit.OwnAccount
open IndependentGuarantee.Cover OwnRecords
open Surety (Moment)
open IndependentGuarantee (Terms)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
abbrev Entry (K P : Type) := K × Settlement K P
abbrev Back (K : Type) := K × Refund K

variable (a : Account K P) (g : Terms K P) (cash : K) (t : Moment)

def expenses := a.settlements.filter fun x => !t.before x.2.receipt.atTime &&
  x.2.receipt.guarantee = g.id && x.2.receipt.cash = cash
def returns := a.refunds.filter fun x => !t.before x.2.atTime && x.2.amount > 0

def check (es : List (Entry K P)) (x : Back K) (_ : PUnit) :
    Except Issue (ForInStep PUnit) :=
  match x with
  | (_,row) =>
    match es.lookup row.payment with
    | some expense =>
      if row.atTime.before expense.receipt.atTime || expense.receipt.amount = 0 ||
          expense.payer != g.guarantor || expense.receipt.discharges != some true then do
        throw Issue.refund
        pure (.yield PUnit.unit)
      else do
        pure PUnit.unit
        pure (.yield PUnit.unit)
    | _ => do
      throw Issue.refund
      pure (.yield PUnit.unit)

def linked (es : List (Entry K P)) (x : Back K) := ∃ e,
  es.lookup x.2.payment = some e ∧ x.2.atTime.before e.receipt.atTime = false ∧
  0 < e.receipt.amount ∧ e.payer = g.guarantor ∧ e.receipt.discharges = some true

def skipRow (e : Entry K P) :=
  e.2.payer != g.guarantor || e.2.receipt.discharges = some false || e.2.receipt.amount = 0
def back (rs : List (Back K)) (i : K) :=
  rs.foldl (fun n x => if x.2.payment = i then n + x.2.amount else n) 0
def agreement (e : Entry K P) :=
  ((a.rulesAt g e.2.receipt.atTime).ownLiability).amount e.2.receipt.amount
def applies (i : K) (c : Consent K P) :=
  c.guarantee = g.id && c.guarantor = g.guarantor && c.principal = g.principal &&
    c.payment = i && !t.before c.givenAt
def permission (i : K) :=
  a.consents.foldl (fun n c => if applies g t i c then max n c.limit else n) 0
def allowed (e : Entry K P) :=
  max (agreement a g e) (min (permission a g t e.1) e.2.receipt.amount)

def plus (x y : LiabilityBalance) : LiabilityBalance :=
  ⟨x.paid + y.paid,x.allowed + y.allowed,x.refunded + y.refunded,x.due + y.due⟩

variable (rs : List (Back K))

def line (e : Entry K P) : LiabilityBalance :=
  if skipRow g e then {} else
  ⟨e.2.receipt.amount,allowed a g t e,back rs e.1,allowed a g t e - back rs e.1⟩

def good (e : Entry K P) :=
  skipRow g e = false → e.2.receipt.discharges = some true ∧ back rs e.1 ≤ e.2.receipt.amount

def step (x : Entry K P) (b : LiabilityBalance) : Except Issue (ForInStep LiabilityBalance) :=
  match x with
  | (i,e) =>
    if skipRow g (i,e) then pure (.yield b)
    else do
      pure PUnit.unit
      if e.receipt.discharges.isNone then throw .title
      if back rs i > e.receipt.amount then throw .refund
      pure PUnit.unit
      pure (.yield (plus b ⟨e.receipt.amount,allowed a g t (i,e),back rs i,
        allowed a g t (i,e) - back rs i⟩))

def run : Except Issue LiabilityBalance := do
  let es ← normalize (expenses a g cash t)
  let refunds ← normalize (returns a t)
  let _ ← List.forIn.loop (check g es) refunds PUnit.unit
  let b ← List.forIn.loop (step a g t refunds) es {}
  return b

theorem actual : a.liability g cash t = run a g cash t := by rfl

theorem check_ok (es : List (Entry K P)) (x : Back K) (z : ForInStep PUnit) :
    check g es x PUnit.unit = .ok z ↔ linked g es x ∧ z = .yield PUnit.unit := by
  obtain ⟨i,r⟩ := x
  cases h : es.lookup r.payment with
  | none => simp [check,linked,h,throw,MonadExceptOf.throw,bind,Except.bind]
  | some e =>
    simp [check,linked,h,pure,Except.pure,throw,MonadExceptOf.throw,bind,Except.bind]
    split <;> simp_all
    · intro prior pos payer title
      simp [prior,Nat.ne_of_gt pos,payer,title] at *
    · rename_i ok
      exact ⟨fun h => ⟨Nat.pos_of_ne_zero ok.1.1.2,h.symm⟩,fun h => h.2.symm⟩

theorem checked (es : List (Entry K P)) :
    List.forIn.loop (check g es) rs PUnit.unit = .ok PUnit.unit ↔
      ∀ x ∈ rs, linked g es x := by
  induction rs with
  | nil => simp [List.forIn.loop,pure,Except.pure]
  | cons x xs ih =>
    rw [List.forIn.loop]
    cases h : check g es x PUnit.unit with
    | error err =>
      have bad : ¬ linked g es x := fun v => by
        have q := (check_ok g es x _).mpr ⟨v,rfl⟩
        rw [h] at q; contradiction
      simp [bind,Except.bind,bad]
    | ok z =>
      obtain ⟨l,rfl⟩ := (check_ok ..).mp h
      change List.forIn.loop (check g es) xs PUnit.unit = .ok _ ↔ _
      simp [ih,l]

theorem step_ok (x : Entry K P) (b : LiabilityBalance) (z : ForInStep LiabilityBalance) :
    step a g t rs x b = .ok z ↔ good g rs x ∧ z = .yield (plus b (line a g t rs x)) := by
  obtain ⟨i,e⟩ := x
  cases h : skipRow g (i,e) with
  | true => simp [step,good,line,h,pure,Except.pure,plus,eq_comm]
  | false =>
    have ne : e.receipt.discharges ≠ some false := by
      intro q; simp [skipRow,q] at h
    cases q : e.receipt.discharges with
    | none => simp [step,good,line,h,q,pure,Except.pure,throw,MonadExceptOf.throw,bind,Except.bind]
    | some v =>
      cases v
      · contradiction
      by_cases over : back rs i > e.receipt.amount
      · simp [step,good,line,h,q,over,Nat.not_le.mpr over,pure,Except.pure,throw,
          MonadExceptOf.throw,bind,Except.bind]
      simp [step,good,line,h,q,over,Nat.le_of_not_gt over,pure,Except.pure,bind,Except.bind,eq_comm]

def total (es : List (Entry K P)) := es.foldr (fun x z => plus (line a g t rs x) z) {}

theorem counted (es : List (Entry K P)) (b out : LiabilityBalance) :
    List.forIn.loop (step a g t rs) es b = .ok out ↔
      (∀ e ∈ es, good g rs e) ∧ out = plus b (total a g t rs es) := by
  induction es generalizing b with
  | nil => simp [List.forIn.loop,total,pure,Except.pure,plus,eq_comm]
  | cons x xs ih =>
    rw [List.forIn.loop]
    cases h : step a g t rs x b with
    | error err =>
      have bad : ¬ good g rs x := fun v => by
        have q := (step_ok a g t rs x b _).mpr ⟨v,rfl⟩
        rw [h] at q; contradiction
      simp [bind,Except.bind,bad]
    | ok z =>
      obtain ⟨l,rfl⟩ := (step_ok ..).mp h
      change List.forIn.loop (step a g t rs) xs (plus b (line a g t rs x)) = .ok out ↔ _
      rw [ih]
      simp [l,total,plus,Nat.add_assoc]

def Verified (es : List (Entry K P)) (refunds : List (Back K)) :=
  normalize (expenses a g cash t) = .ok es ∧ normalize (returns a t) = .ok refunds ∧
  (∀ x ∈ refunds, linked g es x) ∧ ∀ e ∈ es, good g refunds e

private theorem passed {α β : Type} {x : Except Issue α} {f : α → Except Issue β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ v, x = .ok v ∧ f v = .ok b := by
  cases x with
  | error => contradiction
  | ok v => exact ⟨v,rfl,h⟩

theorem exact_result (b : LiabilityBalance) :
    a.liability g cash t = .ok b ↔
      ∃ es refunds, Verified a g cash t es refunds ∧ b = total a g t refunds es := by
  rw [actual,run]
  constructor
  · intro h
    obtain ⟨es,e,h⟩ := passed h
    obtain ⟨ys,y,h⟩ := passed h
    obtain ⟨⟨⟩,ok,h⟩ := passed h
    obtain ⟨out,run,h⟩ := passed h
    change Except.ok out = _ at h
    cases h
    obtain ⟨valid,eq⟩ := (counted ..).mp run
    exact ⟨es,ys,⟨e,y,(checked ..).mp ok,valid⟩,by simpa [plus] using eq⟩
  · rintro ⟨es,ys,⟨e,y,l,v⟩,rfl⟩
    have q := (checked g ys es).mpr l
    have z := (counted a g t ys es {} (total a g t ys es)).mpr ⟨v,by simp [plus]⟩
    simp [e,y,q,z,bind,Except.bind,pure,Except.pure]
    rw [q]

end Obligations.Audit.OwnAccount
