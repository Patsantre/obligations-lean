import Audit.BookAfterCutCase
namespace Obligations.Audit.BookAfterCutOrder
open BookAfterCut BookSameData BookChronology BookFill.ChargeTests
open RecipientPayment (AmountOnDay)
open Security Surety
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

theorem add (x : AmountOnDay) (xs : History) (d : Nat) :
    totalBy (x::xs) d = (if x.day ≤ d then x.amount else 0) + totalBy xs d := by
  let fn := fun (n : Nat) (a : AmountOnDay) => if a.day ≤ d then n + a.amount else n
  have aux (ys : History) (n : Nat) : ys.foldl fn n = n + ys.foldl fn 0 := by
    induction ys generalizing n with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (fn n y),ih (fn 0 y)]
      dsimp [fn]
      split <;> omega
  change xs.foldl fn (fn 0 x) = _ + xs.foldl fn 0
  rw [aux]
  simp [fn]

theorem totalMono (xs : History) (d e : Nat) (h : d ≤ e) : totalBy xs d ≤ totalBy xs e := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [add,add]
    split <;> split <;> omega

theorem totalAppend (xs ys : History) (d : Nat) :
    totalBy (xs ++ ys) d = totalBy xs d + totalBy ys d := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    rw [List.cons_append,add,add,ih,Nat.add_assoc]

theorem before (ps : History) (d b : Nat) (h : b ≤ endDate.day) :
    totalBy (visible ps d) b = 0 := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    unfold visible at *
    rw [List.filter]
    split
    · rename_i eq
      have a := of_decide_eq_true eq
      rw [add,ih,if_neg (by omega)]
    exact ih

theorem increasing (ps : History) (d e : Nat) (h : d ≤ e) :
    totalBy (visible ps d) d ≤ totalBy (visible ps e) e := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold visible at *
    rw [List.filter,List.filter]
    by_cases u : endDate.day < x.day ∧ x.day ≤ d
    · have v : endDate.day < x.day ∧ x.day ≤ e := by omega
      simp only [decide_eq_true u,decide_eq_true v,add,if_pos u.2,if_pos v.2]
      omega
    simp only [decide_eq_false u]
    split
    · rw [add]; omega
    exact ih

def loan (z : Facts) (ps : History) (d : Nat) :=
  let f := (book z ps d).file
  postedInstallments f.loan f.journal

def past (z : Facts) :=
  let f := (ledger z).file
  postedInstallments f.loan f.journal

theorem totals (z : Facts) (ps : History) (d b : Nat) :
    totalBy (loan z ps d).payments b = totalBy (visible ps d) b + totalBy (past z).payments b := by
  have eq : (loan z ps d).payments = visible ps d ++ (past z).payments := by
    unfold loan past postedInstallments book
    dsimp only
    rw [List.append_assoc]
  rw [eq,totalAppend]

theorem prior (z : Facts) (ps : History) (d b : Nat) (h : b ≤ endDate.day) :
    totalBy (loan z ps d).payments b = totalBy (past z).payments b ∧
    (loanPosition (loan z ps d) (ledger z).file.status (ledger z).file.calendar b).due =
    (loanPosition (past z) (ledger z).file.status (ledger z).file.calendar b).due := by
  have e := totals z ps d b
  rw [before ps d b h,Nat.zero_add] at e
  refine ⟨e,?_⟩
  change ((loan z ps d).position b).due = ((past z).position b).due
  unfold Installments.position Installments.positionAfterReturns
  dsimp only
  rw [e]
  rfl


def ignoreClaim (z : Facts) (x : Filing String String) :=
  let t := (ledger z).file.terms
  x.debt != (past z).id || x.undertaking != t.id || x.claimant != t.creditor ||
    x.respondent != t.surety || decide (x.route = .informalDemand) || endDate.before x.atTime ||
    decide (x.atTime.day < t.effectiveFrom) || !t.activeOn x.atTime.day

def paid (z : Facts) (ps : History) (d : Nat) := totalBy (loan z ps d).payments d

def update (z : Facts) (ps : History) (d : Nat) (x : Filing String String) (r : State) : State :=
  if ignoreClaim z x then r
  else
    let day := x.atTime.day
    let due := (loanPosition (past z) (ledger z).file.status (ledger z).file.calendar (day-1)).due
    let n := if day = 0 then 0 else min x.principalClaimed due
    if x.atTime = endDate then ⟨r.1+n,r.2.1,r.2.2⟩
    else ⟨r.1,max r.2.1 (n - (paid z ps d - totalBy (past z).payments (day-1))),r.2.2+n⟩

theorem step_eq (z : Facts) (ps : History) (d : Nat) (x : Filing String String) (r : State) :
    step (book z ps d).file endDate d x r = .ok (.yield (update z ps d x r)) := by
  let b := x.atTime.day - 1
  let n := if x.atTime.day = 0 then 0 else min x.principalClaimed
    (loanPosition (loan z ps d) (ledger z).file.status (ledger z).file.calendar b).due
  change (if ignoreClaim z x then (Except.ok (.yield r) : Except EndIssue (ForInStep State))
    else if x.atTime = endDate then .ok (.yield ⟨r.1+n,r.2.1,r.2.2⟩)
    else .ok (.yield ⟨r.1,max r.2.1 (n - (paid z ps d - totalBy (loan z ps d).payments b)),r.2.2+n⟩)) = _
  unfold update
  split
  · rfl
  rename_i off
  have h : b ≤ endDate.day := by
    simp [ignoreClaim,Moment.before] at off
    omega
  dsimp only [n]
  rw [(prior z ps d b h).1,(prior z ps d b h).2]
  split <;> rfl


def leState (a b : State) :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

theorem progress (z : Facts) (ps : History) (d e : Nat) (de : d ≤ e) :
    paid z ps d ≤ paid z ps e := by
  unfold paid
  rw [totals,totals]
  exact Nat.add_le_add (increasing ps d e de) (totalMono _ d e de)

def edit (x : Filing String String) (n : Nat) := {x with principalClaimed := n}

theorem compareStep (z : Facts) (ps : History) (d e : Nat) (de : d ≤ e)
    (x : Filing String String) (n m : Nat) (mn : m ≤ n) (a b : State) (h : leState b a) :
    leState (update z ps e (edit x m) b) (update z ps d (edit x n) a) := by
  have pp := progress z ps d e de
  unfold update
  rw [show ignoreClaim z (edit x m) = ignoreClaim z x from rfl,
    show ignoreClaim z (edit x n) = ignoreClaim z x from rfl]
  dsimp only [edit]
  split
  · exact h
  unfold leState at *
  split <;> split <;> dsimp only <;> omega

def stated (d : Nat) (a : Revision) :=
  if a.learned ≤ d then a.amended else a.initial.principalClaimed

theorem revised (d : Nat) (a : Revision) : version d a = edit a.initial (stated d a) := by
  unfold version stated
  split <;> rfl

def run (z : Facts) (ps : History) (d : Nat) (docs : List Revision) (a : State) :=
  docs.foldl (fun s x => update z ps d (version d x) s) a

theorem execute (z : Facts) (ps : History) (d : Nat) (docs : List Revision) (a : State) :
    scan (book z ps d).file endDate d (journal d docs) a = .ok (run z ps d docs a) := by
  induction docs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change scan _ _ _ (version d x :: journal d xs) a = _
    unfold scan
    rw [List.forIn_cons,step_eq]
    exact ih _

theorem shrink (z : Facts) (ps : History) (d e : Nat) (de : d ≤ e)
    (docs : List Revision) (small : ∀ x ∈ docs, stated e x ≤ stated d x)
    (a b : State) (h : leState b a) :
    leState (run z ps e docs b) (run z ps d docs a) := by
  induction docs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    apply ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
      (update z ps d (version d x) a) (update z ps e (version e x) b)
    rw [revised,revised]
    exact compareStep z ps d e de x.initial _ _ (small x (List.Mem.head _)) a b h


variable {z : Facts} {ps : History}
def reading (d : Day z ps) (xs : List Revision) := key d (journal d.day xs)

theorem summary (d : Day z ps) (docs : List Revision) :
    summaryOf (book z ps d.day) endDate d.day (journal d.day docs) =
      run z ps d.day docs ⟨0,0,0⟩ := by
  unfold summaryOf
  rw [execute]
  rfl

theorem narrower (d e : Day z ps) (de : d.day ≤ e.day) (cap : e.amount ≤ d.amount)
    (docs : List Revision) (small : ∀ x ∈ docs, stated e.day x ≤ stated d.day x) :
    below .ordered (reading e docs) (reading d docs) := by
  have t := shrink z ps d.day e.day de docs small ⟨0,0,0⟩ ⟨0,0,0⟩
    ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  rw [←summary d docs,←summary e docs] at t
  exact ⟨cap,t.2.1,t.2.2,t.1⟩

theorem answer (d e : Day z ps) (de : d.day ≤ e.day) (cap : e.amount ≤ d.amount)
    (docs : List Revision) (small : ∀ x ∈ docs, stated e.day x ≤ stated d.day x)
    (f : Choice) (h : follows .ordered f) :
    f (reading e docs) ≤ f (reading d docs) :=
  h _ _ (reachable e _) (reachable d _) (narrower d e de cap docs small)

theorem exampleOrder (docs : List Revision) (small : ∀ x ∈ docs, x.amended ≤ x.initial.principalClaimed)
    (f : Choice) (h : follows .ordered f) :
    f (reading late docs) ≤ f (reading early docs) := by
  apply answer early late (by decide) (by decide) docs _ f h
  intro x hx
  have a := small x hx
  have b : early.day ≤ late.day := by decide
  unfold stated
  split <;> split <;> omega


open BookAfterCutCase (model accepted solved decision105 instance105)
open Consistency
def demo := requests (BookAfterCut.revised 3 9 700 200) 400 200

theorem live (r : Policy) :
    ∃ a, (model minorFile payments9 bill [] [⟨410,25⟩,⟨420,35⟩] r firstDay).admissible a ∧
      a.history early (claim 3 700 true) 400 ∧ a.history late (claim 3 200 true) 200 := by
  let a : Assessment (Wants minorFile payments9) Unit :=
    ⟨BookAfterCut.asks demo,endDate,BookBankGap.actual.known,()⟩
  have t : ∀ v ys n, a.history v ys n → v.day ≤ a.knownThrough.day := by
    intro v ys n h
    change (v,ys,n) ∈ demo at h
    simp [demo,requests] at h
    rcases h with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> change _ ≤ BookBankGap.actual.known.day <;> decide
  obtain ⟨fr,b,w⟩ := instance105 r
  have prev : ∀ p ∈ [BookBeneficiary.Point.mk 410 25,⟨420,35⟩], p.reimbursed ≤ 420 := by simp
  obtain ⟨ok,h,k⟩ := (BookAfterCutCase.joint105 _ _ _ _ _ _ firstDay _ prev b).mp w
  exact ⟨a,⟨rfl,rfl,by change firstDay.day ≤ BookBankGap.actual.known.day; decide,t,fr,prev,ok,h,k⟩,
    List.Mem.head _,List.Mem.tail _ (List.Mem.head _)⟩

def different (r : Policy) :=
  solved minorFile payments9 bill [] [⟨410,25⟩,⟨420,35⟩] r
    (BookAfterCut.asks (requests (BookAfterCut.revised 7 10 700 700) 0 300))

theorem split105 : different .common ∧ ¬ different .ordered := by
  unfold different
  rw [←decision105 _ _ _ _ _ .common firstDay,←decision105 _ _ _ _ _ .ordered firstDay]
  decide

end Obligations.Audit.BookAfterCutOrder
