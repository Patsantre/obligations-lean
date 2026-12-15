import Audit.BookClaimMutualBridge
import Audit.BookTraceLoanNetPrincipal
namespace Obligations.Audit.BookClaimLimit
open Surety
open BookFill.Intake.OriginTrace.Capital.Net
open BookClaimMutualBridge
open BookClaimReleaseTerms BookClaimReleaseRun
open BookOverdue (day)
open BookClaimBook
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Contract := Terms String String
abbrev Journal := List (Receipt String)
variable (r : Novation.Result String) (prior t : Contract)

theorem link (h : r.suretyTerms prior = some t) :
    t = {prior with scope := .specified r.deed.replacement.target.duty} := by
  unfold Novation.Result.suretyTerms at h
  simp only [bind,Option.bind] at h
  split at h
  · contradiction
  · dsimp only at h
    split at h <;> first | contradiction | exact (Option.some.inj h).symm

theorem budget (h : r.suretyTerms prior = some t) (date : Nat) (j : Journal) :
    t.remainingLimit date j = prior.remainingLimit date j := by
  rw [link r prior t h]
  rfl

open BookClaimHistory (Ledger)
open BookClaimReplay (Calc)

def due (cut : Moment) (balance : Nat) :=
  if cut.before r.deed.replacement.firstLate then 0 else balance

def ask (cut : Moment) (j : Journal) (facts : DemandFacts) (balance : Nat) :=
  let key := r.deed.replacement.target
  t.amount cut.day [{principalDebt t key.duty key.creditor cut.day j facts (due r cut balance) with debtor := key.debtor}] j

def exposure (cut : Moment) (j : Journal) (facts : DemandFacts) (balance : Nat) :=
  let key := r.deed.replacement.target
  clamp (prior.remainingLimit cut.day j)
    (gross t key.duty key.creditor cut.day facts (due r cut balance))

def assess (b : Ledger) (cut known : Moment) (j : Journal) (facts : DemandFacts) :
    Calc (Option (Except Issue Nat)) := do
  let n ← b.remaining r.deed.replacement.target cut known
  return (r.suretyTerms prior).map (fun terms => ask r terms cut j facts n)

theorem exactAmount (b : Ledger) (cut known : Moment) (j : Journal) (facts : DemandFacts)
    (n : Nat) (ok : b.remaining r.deed.replacement.target cut known = .ok n)
    (h : r.suretyTerms prior = some t) (valid : t.check = .ok ())
    (parties : r.deed.replacement.target.debtor = t.debtor) :
    assess r prior b cut known j facts = .ok (some (.ok (exposure r prior t cut j facts n))) := by
  simp only [assess,ok,bind,Except.bind,pure,Except.pure,h,Option.map,ask,exposure,parties]
  rw [← budget r prior t h]
  exact congrArg (fun x => Except.ok (some x)) (amount_principal t r.deed.replacement.target.duty
    r.deed.replacement.target.creditor cut.day j facts (due r cut n) valid)

theorem bound (cut : Moment) (j : Journal) (facts : DemandFacts) (n : Nat) :
    exposure r prior t cut j facts n ≤ n := by
  unfold exposure
  dsimp only
  have le : due r cut n ≤ n := by unfold due;split <;> omega
  unfold clamp gross
  cases prior.remainingLimit cut.day j <;> simp only [Option.elim] <;> split <;> omega

def contract (limit : Nat) : Contract :=
  {id := "S",debtor := reverseKey.debtor,creditor := reverseKey.creditor,surety := provider,
    formation := .writtenAgreement,scope := .specified reverseKey.duty,
    effectiveFrom := 0,totalPaymentLimit := some limit}

def sample (k z w limit paid : Nat) (consent : Bool) : Calc (Option (Except Issue Nat)) := do
  let result ← (BookClaimMutualBridge.replace k consent).apply (file k z .basis none none).book (day 20) (day 20)
  let out ← (forgiveLoan w).apply result.book (day 20) (day 20)
  assess result (contract limit) out.book (day 20) (day 20)
    [⟨reverseKey.duty,10,.interest,paid,some "S"⟩] {}

theorem examples :
    sample 3 87 1 3 2 false = .ok none ∧
    sample 3 87 1 3 2 true = .ok (some (.ok 1)) ∧
    sample 3 87 3 3 0 true = .ok (some (.ok 0)) := by
  exact ⟨rfl,rfl,rfl⟩

theorem noTransfer (b : Ledger) (cut known : Moment) (j : Journal) (facts : DemandFacts)
    (n : Nat) (ok : b.remaining r.deed.replacement.target cut known = .ok n)
    (absent : r.suretyTerms prior = none) :
    assess r prior b cut known j facts = .ok none := by
  simp only [assess,ok,bind,Except.bind,pure,Except.pure,absent,Option.map]

theorem limitBound (cut : Moment) (j : Journal) (facts : DemandFacts) (n cap : Nat)
    (limit : prior.totalPaymentLimit = some cap) :
    exposure r prior t cut j facts n ≤ cap - received j cut.day (fun x => x.under = some prior.id) := by
  simp only [exposure,Terms.remainingLimit,limit,Option.map,clamp,Option.elim]
  exact Nat.min_le_right _ _

theorem monotone (cut : Moment) (j : Journal) (facts : DemandFacts) (m n : Nat) (le : m ≤ n) :
    exposure r prior t cut j facts m ≤ exposure r prior t cut j facts n := by
  unfold exposure
  dsimp only
  unfold clamp gross due
  cases prior.remainingLimit cut.day j <;> simp only [Option.elim] <;> split <;>
    first | exact Nat.le_refl _ | split <;> omega

open BookClaimMutualReview
open BookClaimReplay
open BookFill.Sales.Timed.OrderAudit.Timeline.Portfolio (Reorder)

def agreed (cut known : Moment) (ds : List Doc) (n : Nat) :=
  check (r.book.throughDate cut) cut known [(r.deed.replacement.target,.whole)] ds =
    some (.balances [n])

theorem readBalance (cut known : Moment) (ds xs : List Doc) (n : Nat)
    (ok : agreed r cut known ds n) (order : Reorder ds xs) :
    ∃ b, sequence cut known (r.book.throughDate cut) xs = .ok b ∧
      b.remaining r.deed.replacement.target cut known = .ok n := by
  have a := (complete _ _ _ _ _ _).mp ok xs order
  unfold report at a
  cases e : sequence cut known (r.book.throughDate cut) xs with
  | error err => rw [e] at a; contradiction
  | ok b =>
    refine ⟨b,rfl,?_⟩
    rw [e] at a
    change (match (b.remaining r.deed.replacement.target cut known).bind
      (fun x => Except.ok [x]) with
      | .ok ns => Answer.balances ns
      | .error err => .failed err) = _ at a
    cases h : b.remaining r.deed.replacement.target cut known with
    | error err => rw [h] at a; contradiction
    | ok value => rw [h] at a; exact congrArg Except.ok (List.cons.inj (Answer.balances.inj a)).1

def stable (cut known : Moment) (ds : List Doc) (n : Nat) :=
  ∀ xs, Reorder ds xs → ∃ b, sequence cut known (r.book.throughDate cut) xs = .ok b ∧
    ∀ prior j facts,
      assess r prior b cut known j facts =
        .ok ((r.suretyTerms prior).map (fun u => ask r u cut j facts n)) ∧
      ∀ t, r.suretyTerms prior = some t → t.check = .ok () →
        r.deed.replacement.target.debtor = t.debtor →
        ∃ a, assess r prior b cut known j facts = .ok (some (.ok a)) ∧ a ≤ n ∧
          ∀ cap, prior.totalPaymentLimit = some cap →
            a ≤ cap - received j cut.day (fun x => x.under = some prior.id)

theorem allOrders (cut known : Moment) (ds : List Doc) (n : Nat)
    (ok : agreed r cut known ds n) : stable r cut known ds n := by
  intro xs order
  obtain ⟨b,seq,read⟩ := readBalance r cut known ds xs n ok order
  refine ⟨b,seq,?_⟩
  intro prior j facts
  constructor
  · unfold assess; rw [read];rfl
  intro t h valid parties
  exact ⟨_,exactAmount r prior t b cut known j facts n read h valid parties,
    bound r prior t cut j facts n,limitBound r prior t cut j facts n⟩

open BookClaimPolicyModel (View)
open BookClaimBookModel (Input Result)
open AssignedSetoff (Reading)

def consistent (v : View) (o : Result) :=
  joint v o ∧
  ∀ (a : Novation.Deed String) (out : Novation.Result String),
    a.apply o.2.book (day 20) (day 20) = .ok out → out.status = .replaced →
      ∀ cut known ds n, agreed out cut known ds n → stable out cut known ds n

theorem witness105 (i : Input) (a : Reading) :
    (∃ o, consistent ⟨i,day 20,day 20,a⟩ o) ↔
    0 < i.k ∧ i.z ≤ i.k*29 ∧ BookClaimPolicyModel.ready i a := by
  rw [← BookClaimMutualBridge.witness105]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1⟩,fun ⟨o,h⟩ => ⟨o,h,fun _ out _ _ => allOrders out⟩⟩

theorem unique (v : View) (x y : Result) (p : consistent v x) (q : consistent v y) : x = y :=
  BookClaimMutualBridge.unique _ _ _ p.1 q.1

end Obligations.Audit.BookClaimLimit
