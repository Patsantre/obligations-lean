import Audit.BookClaimJournal
namespace Obligations.Audit.BookClaimPortions
open PaymentAllocation BookClaimDivision BookClaimJournal BookPointLinks
open BookClaimOpening (File source)
open BookUnified (ledger105)
open Surety (Moment)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Case where
  other : File
  seen : Moment
  rows : List Row

variable (c : Case)
def bundle : BookClaimReview.Bundle :=
  ⟨[c.other],[],c.seen,"остаток",[]⟩

def opening : Amounts := ⟨ledger105.balance,(source c.other).principal⟩

def ordered : List Row → Bool
  | [] => true
  | r::rs => rs.all (fun q => r.money.whenPaid.before q.money.whenPaid) && ordered rs

def prepared :=
  BookClaimReview.ready (bundle c) &&
  decide ((source c.other).target.debtor = ledger105.principal ∧
    (source c.other).target.creditor = ledger105.beneficiary) &&
  ordered c.rows && distinct (c.rows.map Row.money) &&
  c.rows.all (fun r => sure ledger105 c.seen r.money)

def accepted :=
  BookClaimReview.initial (bundle c) ∧
  (source c.other).target.debtor = ledger105.principal ∧
  (source c.other).target.creditor = ledger105.beneficiary ∧
  ordered c.rows = true ∧ separate (c.rows.map Row.money) ∧
  ∀ r ∈ c.rows, sure ledger105 c.seen r.money = true

theorem prepared_iff : prepared c = true ↔ accepted c := by
  simp only [prepared,accepted,Bool.and_eq_true,BookClaimReview.ready_iff,
    decide_eq_true_eq,and_assoc,distinct_iff,List.all_eq_true]

theorem separate_ids (xs ys : List Receipt) (same : xs.map Receipt.id = ys.map Receipt.id)
    (clean : separate ys) : separate xs := by
  induction xs generalizing ys with
  | nil => trivial
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map,List.cons.injEq] at same
      refine ⟨?_,ih _ same.2 clean.2⟩
      intro r h
      have m := List.mem_map_of_mem Receipt.id h
      rw [same.2] at m
      obtain ⟨s,a,e⟩ := List.mem_map.mp m
      rw [same.1,←e]
      exact clean.1 s a

theorem confirmed (seen : Moment) (b : Amounts) (rs : List Row) (xs : List Line)
    (h : follows b rs xs) (surely : ∀ r ∈ rs, sure ledger105 seen r.money = true) :
    (∀ p ∈ portions rs xs, sure ledger105 seen p = true) ∧
    paid (sure ledger105 seen) (portions rs xs) = (sums xs).share.first := by
  induction rs generalizing b xs with
  | nil => cases xs <;> first | exact ⟨by simp [portions],rfl⟩ | contradiction
  | cons r rs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,u⟩ := ih _ _ h.2 (fun q m => surely q (List.mem_cons_of_mem _ m))
      have yes : sure ledger105 seen {r.money with amount := x.share.first} = true :=
        surely r (List.mem_cons_self ..)
      simp only [portions,List.mem_cons,paid,yes,if_true,u,sums]
      exact ⟨fun p m => m.elim (fun eq => eq.symm ▸ yes) (a p),trivial⟩

theorem complete (xs : List Line) (h : follows (opening c) c.rows xs)
    (ok : accepted c) :
    separate (portions c.rows xs) ∧
    ∀ f, allows ledger105 c.seen (portions c.rows xs) f →
      (received ledger105 (portions c.rows xs) f ↔ (final (opening c) xs).first = 0) := by
  obtain ⟨_,_,_,_,clean,all⟩ := ok
  have ids := stable_ids _ _ _ h
  refine ⟨separate_ids _ _ (by rw [ids,List.map_map];rfl) clean,?_⟩
  intro f hf
  obtain ⟨yes,paidEq⟩ := confirmed _ _ _ _ h all
  have back := payment_mono (portions c.rows xs) f (sure ledger105 c.seen)
    (fun p m _ => yes p m)
  have forth := (bounds _ _ _ _ hf).1
  have money : (final (opening c) xs).first + (sums xs).share.first = ledger105.balance :=
    (conservation _ _ _ h).1
  unfold received
  omega

theorem verdict_exact (xs : List Line) (h : follows (opening c) c.rows xs) (ok : accepted c) :
    verdict ledger105 c.seen (portions c.rows xs) =
      some (decide ((final (opening c) xs).first = 0)) := by
  have iff := (complete c xs h ok).2
  by_cases a : (final (opening c) xs).first = 0
  · rw [decide_eq_true a]
    exact (settled ..).mpr fun f m => (iff f m).mpr a
  rw [decide_eq_false a]
  exact (short ..).mpr fun f m x => a ((iff f m).mp x)

def solve : Option (Except Failure (List Line)) :=
  if prepared c then some (run (opening c) c.rows) else none

theorem solves (xs : List Line) :
    solve c = some (.ok xs) ↔ accepted c ∧ follows (opening c) c.rows xs := by
  rw [solve,←prepared_iff,←run_iff]
  cases prepared c <;> simp

theorem stopped (i : Nat) (p : Problem) :
    solve c = some (.error ⟨i,p⟩) ↔
    accepted c ∧ firstFailure (opening c) c.rows i p := by
  rw [solve,←prepared_iff,←BookClaimJournal.failure]
  cases prepared c <;> simp

theorem decline : solve c = none ↔ ¬ accepted c := by
  rw [solve,←prepared_iff]
  cases prepared c <;> simp

end Obligations.Audit.BookClaimPortions
