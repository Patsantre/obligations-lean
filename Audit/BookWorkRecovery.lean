import Audit.BookWorkCover
import Audit.IntercreditorConsistency
import Audit.SubsidiaryBalanceConsistency

namespace Obligations.Audit.BookWork
open Consistency Composition
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (h : BookElection.Hearing file)

/-- После выбора одного способа расчёта кредитор получает платёж как младший.
Субсидиарное основание касается только исходного требования. -/
structure Flow (file : BookElection.File P) (amount : Nat) where
  senior : P
  other : senior ≠ file.seller ∧ senior ≠ file.buyer
  seniorDebt : Nat
  guarantor : P
  distinct : guarantor ≠ file.seller ∧ guarantor ≠ file.buyer
  paid : Nat
  within : paid ≤ amount
  share : Nat
  part : share ≤ paid
  limit : share ≤ seniorDebt
  transfers : List (Moment × Nat)
  call : Nat
  response : Nat

variable {amount : Nat} (flow : Flow file amount)
def stamp (offset : Nat) : Moment := ⟨h.day+offset,0⟩
def allocation : Assessment IntercreditorConsistency.History Unit :=
  ⟨⟨⟨flow.seniorDebt,amount⟩,⟨flow.paid,flow.within⟩,stamp file h 2,
    flow.share,flow.part,flow.limit,flow.transfers⟩,stamp file h 5,stamp file h 5,()⟩

def sent := (IntercreditorConsistency.posted (allocation file h flow).history (allocation file h flow).cut).foldr
  (fun n rest => n + rest) 0

def priorityLaw :=
  let a := allocation file h flow
  IntercreditorConsistency.allocation.admissible a ∧
  ∃ p, Witness IntercreditorConsistency.allocation a p ∧
    p.claims.junior = amount - flow.paid + sent file h flow ∧
    p.claims.senior + sent file h flow = flow.seniorDebt ∧
    p.stillToForward + sent file h flow = flow.share ∧
    p.claims.total + flow.paid = flow.seniorDebt + amount

theorem priority_read (valid : IntercreditorConsistency.allocation.admissible (allocation file h flow)) :
    priorityLaw file h flow := by
  obtain ⟨p,w⟩ := IntercreditorConsistency.allocation_realizable _ valid
  obtain ⟨total,senior,left⟩ := w.1
  have eq : p.claims.senior + sent file h flow = flow.seniorDebt := by
    unfold sent
    refine Eq.trans ?_ senior
    apply congrArg (p.claims.senior + ·)
    generalize IntercreditorConsistency.posted (allocation file h flow).history (allocation file h flow).cut = rows
    induction rows with
    | nil => rfl
    | cons n rest ih =>
      rw [List.foldr,ih]
      rfl
  change p.claims.senior + p.claims.junior + flow.paid = flow.seniorDebt + amount at total
  have within := flow.within
  refine ⟨valid,p,w,by omega,eq,?_,total⟩
  change _ = flow.share at left
  change _ = flow.seniorDebt at senior
  omega

def debtRef : Subsidiary.Ref String P :=
  ⟨file.work,"дополнительная ответственность","RUB",file.seller,file.buyer,flow.guarantor⟩

def receipt : Subsidiary.Payment String P :=
  ⟨debtRef file flow,"поступление",file.buyer,file.seller,.ordinary,flow.paid,stamp file h 2,stamp file h 2⟩

def secondary : Subsidiary.Case String P :=
  let r := debtRef file flow
  let debt : Security.Installments String P :=
    ⟨file.work,file.buyer,file.seller,h.day,amount,[⟨h.day+1,amount⟩],by simp,[]⟩
  {ledger := ⟨r,debt,stamp file h 5,[receipt file h flow]⟩,basis := .contract r.basis,
   applies := .decided true (stamp file h 0),effective := stamp file h 0,
   calls := [{ref := r,id := "требование",byParty := file.seller,toParty := file.buyer,
              served := stamp file h 3,known := stamp file h 3,amount := flow.call,
              respondBy := some (stamp file h flow.response)}],
   completeThrough := stamp file h 5}

def request (called : Nat) : Assessment (SubsidiaryBalanceConsistency.History String P) Unit :=
  ⟨⟨secondary file h flow,[receipt file h flow],called,0,0⟩,stamp file h 5,stamp file h 5,()⟩

def stock :=
  let c := secondary file h flow
  let units := c.ledger.outstanding [receipt file h flow] (stamp file h 5)
  units.hi - units.lo

def supported (called : Nat) :=
  IntercreditorConsistency.allocation.admissible (allocation file h flow) ∧
  (SubsidiaryBalanceConsistency.model String P Nat).admissible (request file h flow called) ∧
  stock file h flow + flow.paid = amount

def recoveryLaw (called due extra : Nat) :=
  supported file h flow called ∧ priorityLaw file h flow ∧
  ∃ pos, Witness (SubsidiaryBalanceConsistency.model String P Nat) (request file h flow called)
    (pos,debtRef file flow) ∧
    (secondary file h flow).position (stamp file h 5) (stamp file h 5) = .ok pos ∧
    pos.primary = due ∧ pos.againstAdditional = extra ∧ extra ≤ due ∧
    due + flow.paid = amount ∧ due + sent file h flow + (flow.seniorDebt - sent file h flow) +
      flow.paid = amount + flow.seniorDebt

theorem recovery_exact (called due extra : Nat) :
    recoveryLaw file h flow called due extra ↔
    supported file h flow called ∧ due = amount - flow.paid ∧ extra = min due called := by
  constructor
  · rintro ⟨ok,_,pos,w,_,primary,other,_,sum,_⟩
    have eq := congrArg Prod.fst w.1.1
    change pos = _ at eq
    rw [eq] at primary other
    change stock file h flow = due at primary
    change min (stock file h flow) called - min (min (stock file h flow) called) 0 = extra at other
    exact ⟨ok,by omega,by omega⟩
  · rintro ⟨ok,rfl,rfl⟩
    have rights := priority_read file h flow ok.1
    obtain ⟨⟨pos,r⟩,w⟩ := SubsidiaryBalanceConsistency.subsidiary_realizable _ ok.2.1
    have key : r = debtRef file flow := congrArg Prod.snd w.1.1
    subst r
    have read : (secondary file h flow).position (stamp file h 5) (stamp file h 5) = .ok pos :=
      w.2 () (fun _ n => n) (.accounting _) rfl
    have eq := congrArg Prod.fst w.1.1
    change pos = _ at eq
    have primary : pos.primary = stock file h flow := by rw [eq]; rfl
    have other : pos.againstAdditional =
        min (stock file h flow) called - min (min (stock file h flow) called) 0 := by rw [eq]; rfl
    obtain ⟨p,_,_,senior,_⟩ := rights.2
    have total := ok.2.2
    exact ⟨ok,rights,pos,w,read,by omega,by omega,by omega,by omega,by omega⟩

theorem unique_recovery {called due extra called' due' extra' : Nat}
    (one : recoveryLaw file h flow called due extra)
    (two : recoveryLaw file h flow called' due' extra') :
    called = called' ∧ due = due' ∧ extra = extra' := by
  obtain ⟨ok,first,part⟩ := (recovery_exact _ _ _ _ _ _).mp one
  obtain ⟨ok',second,part'⟩ := (recovery_exact _ _ _ _ _ _).mp two
  have common : ∀ f, (secondary file h flow).procedure ≠ .replaces f := by
    intro f; exact fun eq => nomatch eq
  have seen := (ok.2.1.2.2.2.2.2.2 common).1
  have seen' := (ok'.2.1.2.2.2.2.2.2 common).1
  have same : called = called' := Except.ok.inj (seen.symm.trans seen')
  exact ⟨same,first.trans second.symm,by rw [part,part',first,second,same]⟩

end Obligations.Audit.BookWork
