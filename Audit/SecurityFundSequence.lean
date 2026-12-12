import Audit.SecurityFundDischarge

namespace Obligations.Audit.SecurityFundSequence
open SecurityPayment SecurityFundDischarge Consistency
variable [DecidableEq K] [DecidableEq P]
abbrev File (K P : Type) := Assessment (SecurityFundConsistency.Entry K P) Unit

def capped (a : File K P) (n : Nat) : File K P :=
  {a with history := {a.history with maximum := n}}

def after (a : File K P) : File K P :=
  let e := a.history
  let updated := {e.debt with fromFund := e.debt.fromFund + draw e}
  {a with history := {e with state := e.state.applyCredit e.terms e.id e.maximum, debt := updated}}

def run (a : File K P) : List Nat → File K P
  | [] => a
  | n :: ns => run (after (capped a n)) ns

/-- На каждом шаге остаток по исполнению подтверждён обеими моделями. -/
def verified (a : File K P) : List Nat → Prop
  | [] => True
  | n :: ns =>
    let step := capped a n
    let next := after step
    (∃ o, Composition.Witness dischargeModel step (next.history.state,o) ∧
      o (.debt .first) = next.history.debt.remaining) ∧ verified next ns

private theorem step_valid (a : File K P) (ok : dischargeModel.admissible a) :
    dischargeModel.admissible (after a) := by
  obtain ⟨⟨⟨found,key,overlap⟩,clock⟩,money⟩ := ok
  refine ⟨⟨⟨creditLookup _ _ _ _ _ found key,key,?_⟩,clock⟩,money⟩
  change a.history.debt.inPosition ≤ a.history.debt.directlyPaid + (a.history.debt.fromFund + draw a.history) + a.history.debt.dischargedOtherwise
  omega

theorem verify (a : File K P) (ns : List Nat) (ok : dischargeModel.admissible a) :
    verified a ns ∧ dischargeModel.admissible (run a ns) := by
  induction ns generalizing a with
  | nil => exact ⟨trivial,ok⟩
  | cons n ns ih =>
    let step := capped a n
    let next := after step
    have input : dischargeModel.admissible step := ok
    have ready := step_valid step input
    obtain ⟨⟨s,o⟩,w⟩ := jointly_realizable step input
    have hs : s = next.history.state := (w.2 (.inl ()) (.inl ()) (.inl (.posted _)) rfl).symm
    subst s
    obtain ⟨d,hd,due,_⟩ := w.1.2.2
    have lookup := ready.1.1.1
    have eq : d = next.history.debt := Option.some.inj (hd.symm.trans lookup)
    obtain ⟨tail,last⟩ := ih next ready
    exact ⟨⟨⟨o,w,eq ▸ due.symm⟩,tail⟩,last⟩

private theorem accounting (a : File K P) (ok : dischargeModel.admissible a) :
    let b := after a
    b.history.debt.remaining + draw a.history = a.history.debt.remaining ∧
    b.history.debt.outstanding + draw a.history = a.history.debt.outstanding ∧
    b.history.state.fund.held + draw a.history = a.history.state.fund.held ∧
    b.history.state.fund.used = a.history.state.fund.used + draw a.history := by
  obtain ⟨found,key,overlap⟩ := ok.1.1
  obtain ⟨d,hd,h₁,h₂,h₃,h₄,_⟩ := creditBalances _ _ _ _ _ found key overlap
  have eq := Option.some.inj (hd.symm.trans (step_valid a ok).1.1.1)
  rw [eq] at h₁ h₂
  exact ⟨h₁,h₂,h₃,h₄⟩

def total : List Nat → Nat
  | [] => 0
  | n :: ns => n + total ns

/-- При неизменных долге, условиях и сроках все промежуточные лимиты
расходуют один и тот же доступный остаток. -/
theorem balances (a : File K P) (ns : List Nat) (ok : dischargeModel.admissible a) :
    let final := (run a ns).history
    let used := draw (capped a (total ns)).history
    final.debt.remaining + used = a.history.debt.remaining ∧
    final.debt.outstanding + used = a.history.debt.outstanding ∧
    final.state.fund.held + used = a.history.state.fund.held ∧
    final.state.fund.used = a.history.state.fund.used + used := by
  induction ns generalizing a with
  | nil => simp [run,total,draw,capped]
  | cons n ns ih =>
    let step := capped a n
    let next := after step
    have valid : dischargeModel.admissible step := ok
    obtain ⟨due,full,held,used⟩ := accounting step valid
    obtain ⟨laterDue,laterFull,laterHeld,laterUsed⟩ := ih next (step_valid step valid)
    have sum : draw (capped a (total (n :: ns))).history =
        draw step.history + draw (capped next (total ns)).history := by
      change next.history.debt.remaining + draw step.history = a.history.debt.remaining at due
      change next.history.state.fund.held + draw step.history = a.history.state.fund.held at held
      cases elig : eligibleDebt a.history.terms a.history.debt.debt with
      | false => simp [draw,capped,step,next,after,elig]
      | true =>
        have same : eligibleDebt next.history.terms next.history.debt.debt = true := elig
        simp only [draw,capped,step,total,elig,same,if_true] at due held ⊢
        omega
    change _ + draw (capped a (total (n :: ns))).history = _ ∧ _
    rw [sum]
    change (run next ns).history.debt.remaining + _ = step.history.debt.remaining ∧
      (run next ns).history.debt.outstanding + _ = step.history.debt.outstanding ∧
      (run next ns).history.state.fund.held + _ = step.history.state.fund.held ∧
      (run next ns).history.state.fund.used = step.history.state.fund.used + _
    simp only [sum,next] at *
    omega

theorem refund_preserved (a : File K P) (ns : List Nat) (ok : dischargeModel.admissible a) :
    let final := (run a ns).history
    final.state.refund final.terms = a.history.state.refund a.history.terms := by
  induction ns generalizing a with
  | nil => rfl
  | cons n ns ih =>
    let step := capped a n
    have valid : dischargeModel.admissible step := ok
    obtain ⟨found,key,overlap⟩ := valid.1.1
    obtain ⟨_,_,_,_,_,_,refund⟩ := creditBalances _ _ _ n _ found key overlap
    exact (ih (after step) (step_valid step valid)).trans refund

/-- Распоряжения держателя при едином договорном пределе для этого
требования. Остаток предела пересчитывается по фактически зачтённой сумме. -/
def limitedCaps (a : File K P) (limit : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns =>
    let available := min n (limit - a.history.debt.fromFund)
    available :: limitedCaps (after (capped a available)) limit ns

private def room (a : File K P) (limit : Nat) :=
  min (limit - a.history.debt.fromFund) (min a.history.state.fund.held a.history.debt.remaining)

private theorem limited_draw (a : File K P) (n limit : Nat)
    (eligible : eligibleDebt a.history.terms a.history.debt.debt = true) :
    draw (capped a (min n (limit - a.history.debt.fromFund))).history = min n (room a limit) := by
  simp only [draw,capped,eligible,if_true,room]
  omega

private theorem fill (capacity n m : Nat) :
    min n capacity + min m (capacity - min n capacity) = min (n+m) capacity := by omega

theorem limited_total (a : File K P) (limit : Nat) (ns : List Nat)
    (ok : dischargeModel.admissible a) :
    let final := (run a (limitedCaps a limit ns)).history
    final.debt.fromFund = a.history.debt.fromFund +
      draw (capped a (min (total ns) (limit - a.history.debt.fromFund))).history := by
  induction ns generalizing a with
  | nil => simp [run,limitedCaps,draw,capped,total]
  | cons n ns ih =>
    let allowed := min n (limit - a.history.debt.fromFund)
    let step := capped a allowed
    let next := after step
    have valid : dischargeModel.admissible step := ok
    have tail := ih next (step_valid step valid)
    change (run next (limitedCaps next limit ns)).history.debt.fromFund = _
    rw [tail]
    have used : next.history.debt.fromFund = a.history.debt.fromFund + draw step.history := rfl
    obtain ⟨due,_,held,_⟩ := accounting step valid
    change next.history.debt.remaining + draw step.history = a.history.debt.remaining at due
    change next.history.state.fund.held + draw step.history = a.history.state.fund.held at held
    rw [used]
    cases elig : eligibleDebt a.history.terms a.history.debt.debt with
    | false => simp [draw,capped,step,next,after,elig]
    | true =>
      have same : eligibleDebt next.history.terms next.history.debt.debt = true := elig
      have taken : draw step.history = min n (room a limit) := limited_draw a n limit elig
      have remaining : room next limit = room a limit - draw step.history := by
        have d : next.history.debt.remaining = a.history.debt.remaining - draw step.history := by omega
        have f : next.history.state.fund.held = a.history.state.fund.held - draw step.history := by omega
        simp only [room,used,d,f,Nat.sub_add_eq,Nat.sub_min_sub_right]
      rw [← used,limited_draw next _ _ same,limited_draw a _ _ elig,remaining,used,taken,Nat.add_assoc]
      exact congrArg (a.history.debt.fromFund + ·) (fill _ _ _)

private def exampleFile (currency : Nat) : File Nat Nat :=
  let d : DebtAccount Nat Nat := { debt := ⟨7,1,2,.money 3,40,.scheduledPayment 60⟩ }
  let t : Terms Nat Nat := { id := 4, giver := 1, holder := 2, asset := .money currency, starts := ⟨0,0⟩, initial := 80, rules := [] }
  ⟨⟨{fund := {received := 80,held := 80}, debts := [(7,d)]},t,7,d,0⟩,⟨1,0⟩,⟨1,0⟩,()⟩

private def report (currency : Nat) (caps : List Nat) :=
  let e := (run (exampleFile currency) caps).history
  (e.debt.remaining,e.debt.outstanding,e.state.fund.held,e.state.fund.used)

#guard report 3 [15] == (25,85,65,15)
#guard report 3 [15,30,10] == (0,60,40,40)
#guard report 4 [15,30,10] == (40,100,80,0)

/-- Проверка через датированный журнал. При договорном пределе 30
из второго распоряжения на 30 остаётся доступно 15. -/
private def journalReport (limit : Option Nat) (day : Nat) :=
  let e := (exampleFile 3).history
  let row (n : Nat) (action : Event Nat Nat) : SecurityPayment.Entry Nat Nat :=
    ⟨e.terms.id,n,⟨n,0⟩,action⟩
  let terms := {e.terms with rules := [⟨7,9,.onInstruction,limit,[]⟩]}
  let file : SecurityPayment.File Nat Nat := ⟨terms,[
    row 1 (.arises e.debt.debt),row 2 (.receipt ⟨1,2,.money 3,80,.fund⟩),row 3 (.fact 9),
    row 4 (.instruct 2 7 15),row 5 (.instruct 2 7 30),row 6 (.instruct 2 7 10)]⟩
  (file.atTime ⟨day,0⟩).toOption.bind fun s => (s.debts.lookup 7).map fun d =>
    (d.remaining,d.outstanding,s.fund.held,s.fund.used)

#guard journalReport none 4 == some (report 3 [15])
#guard journalReport none 6 == some (report 3 [15,30,10])
#guard journalReport (some 30) 5 == some (10,70,50,30)
#guard journalReport (some 30) 6 == some (report 3 [15,15,0])

end Obligations.Audit.SecurityFundSequence
