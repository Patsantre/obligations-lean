import Obligations.PluralObligation
import Obligations.Consistency

namespace Obligations.Audit.PluralConsistency
open PluralObligation Consistency
open PluralObligation.Account (ExternalEvent)

private abbrev Solid (n face : Nat) := Account (Exposure.solidaryDebtors (n := n) (face := face))

def cash : ExternalEvent n → Nat
  | .demand .. | .judgment .. => 0
  | .satisfied _ amount => amount

private theorem after_balance (a : Solid n face) (e : ExternalEvent n) :
    (a.afterEvent e).remaining = a.remaining - cash e := by
  cases e with
  | demand | judgment => rfl
  | satisfied i amount =>
    have eq := a.conserved i amount
    have cap : a.creditable i amount = min amount a.remaining := by
      simp [Account.creditable,Account.claimAmount]
    rw [cap] at eq
    change (a.post i amount).remaining = a.remaining - amount
    omega

private theorem history_balance (a : Solid n face) (events : List (ExternalEvent n)) :
    (events.foldl Account.afterEvent a).remaining =
      a.remaining - events.foldr (fun e rest => cash e + rest) 0 := by
  induction events generalizing a with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.foldl,List.foldr,ih,after_balance,Nat.sub_sub]

structure History (n : Nat) where
  multiple : 2 ≤ n
  face : Nat
  grounds : Grounds
  events : List (Surety.Moment × ExternalEvent n)
  facts : Fin n → SeveralDebtors.ClaimFacts
  commonDefence : Prop

def applicable (g : Grounds) : Prop :=
  g.solidarityByLawOrContract = true ∨ g.indivisiblePerformance = true ∨
    (g.connectedWithBusiness = true ∧ g.businessPresumptionDisplaced = false)

theorem solidary_iff (g : Grounds) : g.regime = .solidary ↔ applicable g := by
  obtain ⟨law,item,business,displaced⟩ := g
  cases law <;> cases item <;> cases business <;> cases displaced <;> simp [Grounds.regime,applicable]

def eventsAt (h : History n) (cut : Surety.Moment) : List (ExternalEvent n) :=
  ((h.events.filter (fun row => !cut.before row.1)).map Prod.snd)

def ledger (h : History n) (cut : Surety.Moment) : Solid n h.face :=
  (eventsAt h cut).foldl Account.afterEvent (.start _)

theorem ledger_remaining (h : History n) (cut : Surety.Moment) :
    (ledger h cut).remaining = h.face - (eventsAt h cut).foldr (fun e rest => cash e + rest) 0 :=
  history_balance (.start _) _

inductive Finding where
  | balance (amount : Nat)
  | passes (requested : Nat) (answer : Bool)

structure Outcome (n : Nat) where
  balance : Nat
  passes : Fin n → Nat → Prop

def solidary : Model (History n) Unit Unit (Fin n) Finding (Outcome n) where
  admissible a := a.knownThrough.before a.cut = false ∧ applicable a.history.grounds
  possible a o :=
    debtorExposure a.history.grounds n a.history.face none = some .solidaryDebtors ∧
    o.balance = a.history.face - (eventsAt a.history a.cut).foldr (fun e rest => cash e + rest) 0 ∧
    ∀ i amount, o.passes i amount ↔ 0 < amount ∧ amount ≤ o.balance ∧
      ¬ a.history.commonDefence ∧ (a.history.facts i).valid ∧
      ¬ ((a.history.facts i).periodExpired ∧ (a.history.facts i).limitationPleaded)
  derives a _ i f := match f with
    | .balance amount => amount = (ledger a.history a.cut).claimAmount i
    | .passes amount b => b = true ↔ (ledger a.history a.cut).passesClaimChecks
        a.history.facts a.history.commonDefence i amount
  satisfies o i f := match f with
    | .balance amount => amount = o.balance
    | .passes amount b => b = true ↔ o.passes i amount
  gap _ _ := False

theorem solidary_realizable : JointlyRealizable (solidary (n := n)) := by
  intro a valid
  let l := ledger a.history a.cut
  refine ⟨⟨l.remaining,l.passesClaimChecks a.history.facts a.history.commonDefence⟩,
    ⟨?_,?_,fun _ _ => Iff.rfl⟩,?_⟩
  · simp [debtorExposure,(solidary_iff _).mpr valid.2]
  · exact history_balance (.start _) _
  · intro _ _ f proof
    cases f <;> exact proof

theorem solidary_compatible : Compatible (solidary (n := n)) :=
  joint_implies_compatible _ solidary_realizable

/-- В том же журнале изменение личного обстоятельства одного должника
сохраняет оценку требования к каждому другому должнику. -/
theorem personal_event_preserves_other (h : History n) (cut : Surety.Moment)
    (changed other : Fin n) (distinct : other ≠ changed) (event : SeveralDebtors.PersonalEvent)
    (requested : Nat) :
    (ledger h cut).passesClaimChecks (SeveralDebtors.record h.facts changed event)
        h.commonDefence other requested ↔
      (ledger h cut).passesClaimChecks h.facts h.commonDefence other requested := by
  simp [Account.passesClaimChecks,SeveralDebtors.record,distinct]

private theorem share_le_total (values : Fin n → Nat) (i : Fin n) : values i ≤ sumMembers n values := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [sumMembers]; omega
    · have bound := ih (fun j => values j.succ) j
      simp only [sumMembers]
      omega

structure SeveralHistory (n : Nat) where
  multiple : 2 ≤ n
  face : Nat
  shares : Division n face
  grounds : Grounds
  payer : Fin n
  day : Surety.Moment
  tendered : Nat

private def posted (h : SeveralHistory n) (cut : Surety.Moment) : Account (.severalDebtors h.shares) :=
  let opening := Account.start (.severalDebtors h.shares)
  if cut.before h.day then opening else opening.post h.payer h.tendered

def several : Model (SeveralHistory n) Unit Unit (Fin n) Nat (Fin n → Nat) where
  admissible a := a.knownThrough.before a.cut = false ∧ ¬ applicable a.history.grounds
  possible a balances :=
    let h := a.history
    debtorExposure h.grounds n h.face (some h.shares) = some (.severalDebtors h.shares) ∧
    ∀ i, balances i = h.shares.amount i - (if i = h.payer ∧ a.cut.before h.day = false then h.tendered else 0)
  derives a _ i b := b = (posted a.history a.cut).claimAmount i
  satisfies result i b := b = result i
  gap _ _ := False

theorem several_realizable : JointlyRealizable (several (n := n)) := by
  intro a valid
  let h := a.history
  have cap := share_le_total h.shares.amount h.payer
  rw [h.shares.covers] at cap
  refine ⟨(posted h a.cut).claimAmount, ⟨?_,?_⟩,fun _ _ _ proof => proof⟩
  · have inactive := valid.2
    cases regime : h.grounds.regime with
    | several => simp [debtorExposure,regime]
    | solidary => exact (inactive ((solidary_iff _).mp regime)).elim
  · intro i
    change (posted h a.cut).claimAmount i = h.shares.amount i - _
    cases time : a.cut.before h.day <;> by_cases who : i = h.payer <;>
      simp [posted,time,who,Ne.symm,Account.claimAmount,Account.start,Account.post,
        Account.attributed,Account.creditable,Account.remaining,Account.received,
        Nat.min_eq_left cap,h] at *
    all_goals omega

theorem several_compatible : Compatible (several (n := n)) :=
  joint_implies_compatible _ several_realizable

end Obligations.Audit.PluralConsistency
