import Audit.BookZeroBaseDocument
namespace Obligations.Audit.BookZeroBase
open Damages CreditorConduct
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable {Act : Type} (f : File K P) (b : Option (Breach K P)) (cut known : Moment)
  (pay : K → Nat → Act)

def applicable : Bool :=
  let rule := f.penalty.elim Penalty.DamagesRule.chooseLoss (·.rule)
  !(rule == .exclusive || rule == .choosePenalty) &&
    match f.actionable b cut known with
    | .ok true => true
    | _ => false

def audit : Option K := do
  if !applicable f b cut known then none
  let .ok receipts := f.entries cut known | none
  let .ok (base,prior) := f.itemize receipts cut known | none
  let .ok (some r) := CreditorConduct.select f.creditorConduct f.ref .allDamages cut | none
  if mismatch r cut known base.net prior then some r.id else none

def strict : Except (Issue K) (Award P Act) :=
  match f.award b cut known pay with
  | .error e => .error e
  | .ok x =>
    match audit f b cut known with
    | some id => .error (.conflictingEntry id)
    | none => .ok x

theorem exact (x : Award P Act) :
    strict f b cut known pay = .ok x ↔
      f.award b cut known pay = .ok x ∧ audit f b cut known = none := by
  cases e : f.award b cut known pay <;> cases h : audit f b cut known <;> simp [strict,e,h]

theorem previous (e : Issue K) (err : f.award b cut known pay = .error e) :
    strict f b cut known pay = .error e := by rw [strict,err]

theorem unchanged (h : applicable f b cut known = false) :
    strict f b cut known pay = f.award b cut known pay := by
  cases e : f.award b cut known pay <;> simp [strict,e,audit,h,bind,Option.bind]

theorem issue (i : K) :
    audit f b cut known = some i ↔
      applicable f b cut known = true ∧ ∃ xs loss prior r,
      f.entries cut known = .ok xs ∧ f.itemize xs cut known = .ok (loss,prior) ∧
      CreditorConduct.select f.creditorConduct f.ref .allDamages cut = .ok (some r) ∧
      mismatch r cut known loss.net prior = true ∧ r.id = i := by
  unfold audit
  cases applicable f b cut known
  · simp [bind,Option.bind]
  cases f.entries cut known with
  | error => simp
  | ok xs =>
    simp
    cases g : f.itemize xs cut known with
    | error => simp
    | ok z =>
      obtain ⟨loss,prior⟩ := z
      cases d : CreditorConduct.select f.creditorConduct f.ref .allDamages cut with
      | error => simp
      | ok opt =>
        cases opt with
        | none => simp
        | some r =>
          cases m : mismatch r cut known loss.net prior <;> simp [m,and_assoc]

theorem preserved (xs : List (Receipt K P)) (loss : Loss) (prior : Nat)
    (entries : f.entries cut known = .ok xs)
    (item : f.itemize xs cut known = .ok (loss,prior)) (nz : loss.net + prior ≠ 0) :
    strict f b cut known pay = f.award b cut known pay := by
  have no : audit f b cut known = none := by
    cases e : audit f b cut known with
    | none => rfl
    | some i =>
      obtain ⟨_,ys,base,n,r,ysEq,ysItem,_,bad,_⟩ := (issue ..).mp e
      cases Except.ok.inj (entries.symm.trans ysEq)
      cases Except.ok.inj (item.symm.trans ysItem)
      simp [mismatch,nz] at bad
  cases e : f.award b cut known pay <;> simp [strict,e,no]

end Obligations.Audit.BookZeroBase
