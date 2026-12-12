import Obligations.AssignedSetoff
import Audit.JointComposition

namespace Obligations.Audit.SetoffAmountConsistency
open Setoff Consistency

private def sumSide (rows : List Match) (active : Bool) (start : Nat) :=
  rows.foldl (fun n x =>
    let part := if active then x.activePart else x.passivePart
    n + (part.hi - part.lo)) start

theorem equal_sides (rows : List Match) (active : Bool) (start : Nat) :
    sumSide rows active start = rows.foldl (fun n x => n+x.units) start := by
  induction rows generalizing start with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,p⟩ := equalExtinction x
    cases active <;> simp only [sumSide,List.foldl_cons,Bool.false_eq_true,if_false,if_true,a,p] <;> apply ih

inductive Finding where
  | counter (n : Nat)
  | assigned (n : Nat)
  | leftWithHolder (n : Nat)

def model (P : Type) : Model (AssignedSetoff.Result P) Unit Unit Unit Finding (Nat × Nat) where
  admissible _ := True
  possible a o := o.1 = a.history.applied ∧
    o.1 + o.2 = a.history.holderBefore ∧
    a.history.retained + o.2 + o.1 = a.history.retained + a.history.holderBefore
  derives a _ _ f :=
    let r := a.history
    let entries := r.ledger.entries.filter (·.declaration == r.notice.id)
    match f with
    | .counter n => n = sumSide entries true 0
    | .assigned n => n = sumSide entries false 0
    | .leftWithHolder n => n = r.holderRemaining
  satisfies o _ f := match f with
    | .counter n | .assigned n => n = o.1
    | .leftWithHolder n => n = o.2
  gap _ _ := False

theorem assignment_realizable : JointlyRealizable (model P) := by
  intro a _
  have bound := a.history.withinShare
  have full := AssignedSetoff.sharesAfterSetoff a.history
  refine ⟨(a.history.applied,a.history.holderRemaining),⟨rfl,?_,full⟩,?_⟩
  · have h : a.history.applied ≤ a.history.holderBefore := bound
    change a.history.applied + (a.history.holderBefore - a.history.applied) = _
    omega
  · intro _ _ f law
    cases f with
    | counter _ => exact law.trans (equal_sides _ true 0)
    | assigned _ => exact law.trans (equal_sides _ false 0)
    | leftWithHolder _ => exact law

/-- Восстановление исходной суммы из одной цепочки уступок и проводок
того заявления, которое было доставлено. Результат включает погашения
до зачёта, неизрасходованную часть цедента и остаток приобретателя. -/
theorem assessed_balance [DecidableEq P] (c : AssignedSetoff.Case P) (other : Discharge.Book String P)
    (basis : AssignedSetoff.Basis P) (n : Notice P) (reading : AssignedSetoff.Reading)
    (awareness) (earlyScope) (r : AssignedSetoff.Result P)
    (run : AssignedSetoff.assess c other basis n reading awareness earlyScope = .ok (some r)) :
    ∃ cut state, n.delivered = some cut ∧ c.chain.atTime cut = .ok state ∧
      r.holder = state.account.holder ∧ r.retained = state.account.retained ∧
      Composition.Witness (model P) ⟨r,cut,cut,()⟩ (r.ledger.applied n.id,r.holderRemaining) ∧
      state.account.discharged + r.retained + r.holderRemaining + r.ledger.applied n.id =
        c.chain.base.claim.quantity := by
  obtain ⟨cut,state,delivery,snapshot,notice,_,_,_,holder,retained,share⟩ :=
    AssignedSetoff.assessed_account c other basis n reading awareness earlyScope r run
  obtain ⟨⟨amount,left⟩,w⟩ := assignment_realizable (⟨r,cut,cut,()⟩ : Assessment _ Unit) trivial
  have amountEq : amount = r.applied := w.1.1
  have leftEq : left = r.holderRemaining := (w.2 () () (.leftWithHolder _) rfl).symm
  have idEq : r.applied = r.ledger.applied n.id := by simp [AssignedSetoff.Result.applied,notice]
  refine ⟨cut,state,delivery,snapshot,holder,retained,amountEq.trans idEq ▸ leftEq ▸ w,?_⟩
  have sum := AssignedSetoff.sharesAfterSetoff r
  have bound := state.account.withinRemaining
  have total := state.account.balanced
  change r.holderBefore = state.account.remaining - state.account.retained at share
  rw [← idEq]
  omega

/-- При раздельной проверке двух трактовок одного дела доля до зачёта,
кредитор и остаток цедента определяются той же цепочкой документов.
Совпадение остатков приобретателя равносильно совпадению сумм зачёта. -/
theorem readings_balance [DecidableEq P] (c : AssignedSetoff.Case P) (other : Discharge.Book String P)
    (basis : AssignedSetoff.Basis P) (n : Notice P) (awareness) (earlyScope) (s p : AssignedSetoff.Result P)
    (book : AssignedSetoff.assess c other basis n .sarbash2016 awareness earlyScope = .ok (some s))
    (later : AssignedSetoff.assess c other basis n .plenum54 awareness earlyScope = .ok (some p)) :
    s.holder = p.holder ∧ s.retained = p.retained ∧ s.holderBefore = p.holderBefore ∧
      s.holderRemaining + s.ledger.applied n.id = p.holderRemaining + p.ledger.applied n.id ∧
      (s.holderRemaining = p.holderRemaining ↔ s.ledger.applied n.id = p.ledger.applied n.id) := by
  obtain ⟨t,a,delivery,snap,ns,_,_,_,hs,rs,bs⟩ :=
    AssignedSetoff.assessed_account c other basis n _ awareness earlyScope s book
  obtain ⟨t',a',delivery',snap',np,_,_,_,hp,rp,bp⟩ :=
    AssignedSetoff.assessed_account c other basis n _ awareness earlyScope p later
  cases Option.some.inj (delivery.symm.trans delivery')
  cases Except.ok.inj (snap.symm.trans snap')
  have left := AssignedSetoff.sharesAfterSetoff s
  have right := AssignedSetoff.sharesAfterSetoff p
  simp only [AssignedSetoff.Result.applied,ns,np] at left right
  exact ⟨hs.trans hp.symm,rs.trans rp.symm,bs.trans bp.symm,by omega,by omega⟩

inductive BarFinding where
  | permitted (v : Option Bool)
  | postings (v : Except (Damages.Issue String) (List Match))

def barredModel (P : Type) [DecidableEq P] :
    Model (Discharge.Book String P × Notice P) Unit Unit Unit BarFinding (List Match) where
  admissible a := a.history.2.active.limitationExpired.atTime a.knownThrough = some true
  possible _ o := o = []
  derives a _ _ f := match f with
    | .permitted v => v = a.history.2.permitted a.knownThrough
    | .postings v => v = (evaluate a.history.1 [a.history.2] a.knownThrough).map Result.entries
  satisfies o _ f := match f with
    | .permitted v => v = some false
    | .postings v => v = .ok o
  gap _ _ := False

theorem barred_realizable [DecidableEq P] : JointlyRealizable (barredModel P) := by
  intro a expired
  have ban := activeLimitationBars a.history.2 a.knownThrough expired
  refine ⟨[],rfl,?_⟩
  intro _ _ f law
  cases f with
  | permitted _ => exact law.trans ban
  | postings _ => exact law.trans (barredNotice _ _ _ ban)

end Obligations.Audit.SetoffAmountConsistency
