import Audit.BookClaimOrder
import Audit.BookClaimLimit
namespace Obligations.Audit.BookClaimOrderJoint
open BookClaimOrder BookClaimMutualReview BookClaimMutualTimeline
open BookClaimReplay (Doc peel)
open BookClaimHistory (Ledger)
open BookClaimMutualTests (reads replay)
open BookClaimMutualSubmit (submit)
open BookClaimLimit (assess ask Contract Journal)
open BookOverdue (day)
open Surety (Moment DemandFacts)
open BookClaimPolicyModel (View)
open BookClaimBookModel (Input Result)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable (start : Ledger) (cut known : Moment) (qs : List Query) (ds : List Doc)
    (es : List Edge) (ns : List Nat)

def realized (xs : List Doc) :=
  ∃ last archive, sequence cut known (start.throughDate cut) xs = .ok last ∧
    Timeline start cut archive last ∧ reads last cut known qs = .ok ns ∧
    last.records = start.records ∧ last.proofs = start.proofs ∧
    ∀ d t u, submit d (refresh start last t) t u =
      submit d {start.throughDate t with releases := archive} t u

theorem realized_iff (init : original start) (xs : List Doc) :
    realized start cut known qs ns xs ↔
      report (start.throughDate cut) cut known qs xs = .balances ns := by
  constructor
  · rintro ⟨last,_,ok,_,read,_⟩
    unfold report
    rw [ok]
    change (match reads last cut known qs with
      | .ok vs => Answer.balances vs
      | .error err => .failed err) = _
    rw [read]
  · intro eq
    unfold report at eq
    dsimp only at eq
    split at eq
    · rename_i ys result
      cases eq
      obtain ⟨last,success,read⟩ := peel result
      obtain ⟨archive,path⟩ := replay start init cut known xs _ last ⟨_,.beginAt cut⟩ success
      have src := (summary _ _ _ _ init path).2
      have recs := congrArg Discharge.Book.records src
      have proof := congrArg Discharge.Book.proofs src
      exact ⟨last,archive,success,path,read,recs,proof,direct _ _ _ _ init path⟩
    · contradiction

def common :=
  (∃ xs, feasible es ds xs) ∧
    ∀ xs, feasible es ds xs → realized start cut known qs ns xs

theorem criterion (init : original start) :
    decideOrder (report (start.throughDate cut) cut known qs) es ds = .agreed (.balances ns) ↔
      common start cut known qs ds es ns := by
  rw [agreed_iff]
  exact ⟨fun h => ⟨h.1,fun xs p => (realized_iff _ _ _ _ _ init xs).mpr (h.2 xs p)⟩,
    fun h => ⟨h.1,fun xs p => (realized_iff _ _ _ _ _ init xs).mp (h.2 xs p)⟩⟩

variable (r : Novation.Result String)

def protectedBalance (n : Nat) :=
  (∃ xs, feasible es ds xs) ∧
  ∀ xs, feasible es ds xs → ∃ last,
    sequence cut known (r.book.throughDate cut) xs = .ok last ∧
    last.remaining r.deed.replacement.target cut known = .ok n ∧
    ∀ (prior : Contract) (j : Journal) (facts : DemandFacts),
      assess r prior last cut known j facts =
        .ok ((r.suretyTerms prior).map (fun t => ask r t cut j facts n)) ∧
      ∀ t, r.suretyTerms prior = some t → t.check = .ok () →
        r.deed.replacement.target.debtor = t.debtor →
        ∃ a, assess r prior last cut known j facts = .ok (some (.ok a)) ∧ a ≤ n ∧
          ∀ cap, prior.totalPaymentLimit = some cap →
            a ≤ cap - Surety.received j cut.day (fun x => x.under = some prior.id)

theorem protected_iff (n : Nat) :
    decideOrder (report (r.book.throughDate cut) cut known [(r.deed.replacement.target,.whole)]) es ds =
      .agreed (.balances [n]) ↔ protectedBalance cut known ds es r n := by
  rw [agreed_iff]
  constructor
  · rintro ⟨existsOrder,all⟩
    refine ⟨existsOrder,?_⟩
    intro xs good
    have a := all xs good
    unfold report at a
    cases e : sequence cut known (r.book.throughDate cut) xs with
    | error err => rw [e] at a; contradiction
    | ok b =>
      rw [e] at a
      change (match (b.remaining r.deed.replacement.target cut known).bind
        (fun x => Except.ok [x]) with
        | .ok vs => Answer.balances vs
        | .error err => .failed err) = _ at a
      have read : b.remaining r.deed.replacement.target cut known = .ok n := by
        cases h : b.remaining r.deed.replacement.target cut known with
        | error err => rw [h] at a; contradiction
        | ok value => rw [h] at a; exact congrArg Except.ok (List.cons.inj (Answer.balances.inj a)).1
      refine ⟨b,rfl,read,?_⟩
      intro prior j facts
      constructor
      · unfold assess; rw [read];rfl
      intro t h valid parties
      exact ⟨_,BookClaimLimit.exactAmount r prior t b cut known j facts n read h valid parties,
        BookClaimLimit.bound r prior t cut j facts n,BookClaimLimit.limitBound r prior t cut j facts n⟩
  · rintro ⟨existsOrder,all⟩
    refine ⟨existsOrder,?_⟩
    intro xs good
    obtain ⟨b,seq,read,_⟩ := all xs good
    unfold report
    rw [seq]
    change (match (b.remaining r.deed.replacement.target cut known).bind
      (fun x => Except.ok [x]) with
      | .ok vs => Answer.balances vs
      | .error err => .failed err) = _
    rw [read]
    rfl

def consistent (v : View) (o : Result) :=
  BookClaimLimit.consistent v o ∧
  (∀ cut known qs ds es ns,
    decideOrder (report (o.2.book.throughDate cut) cut known qs) es ds = .agreed (.balances ns) ↔
    common o.2.book cut known qs ds es ns) ∧
  ∀ (a : Novation.Deed String) (out : Novation.Result String),
    a.apply o.2.book (day 20) (day 20) = .ok out → out.status = .replaced →
      ∀ cut known ds es n,
        decideOrder (report (out.book.throughDate cut) cut known [(out.deed.replacement.target,.whole)]) es ds =
          .agreed (.balances [n]) ↔ protectedBalance cut known ds es out n

theorem extend (v : View) (o : Result) (p : BookClaimLimit.consistent v o) : consistent v o := by
  obtain ⟨_,fresh,free⟩ := BookClaimRelease.allBooks v o p.1.1.1.1
  have init : original o.2.book := by
    refine ⟨?_,fresh⟩
    rw [free]
    intro q mem; cases mem
  exact ⟨p,fun _ _ _ _ _ _ => criterion _ _ _ _ _ _ _ init,
    fun _ out _ _ _ _ _ _ _ => protected_iff _ _ _ _ out _⟩

theorem witness105 (i : Input) (a : Reading) :
    (∃ o, consistent ⟨i,day 20,day 20,a⟩ o) ↔
    0 < i.k ∧ i.z ≤ i.k*29 ∧ BookClaimPolicyModel.ready i a := by
  rw [← BookClaimLimit.witness105]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1⟩,fun ⟨o,h⟩ => ⟨o,extend _ o h⟩⟩

theorem unique (v : View) (x y : Result) (p : consistent v x) (q : consistent v y) : x = y :=
  BookClaimLimit.unique _ _ _ p.1 q.1

theorem withArchive (v : View) (o : Result) (p : consistent v o) :
    (∃ x, consistent v x ∧ common x.2.book cut known qs ds es ns) ↔
    decideOrder (report (o.2.book.throughDate cut) cut known qs) es ds = .agreed (.balances ns) := by
  rw [p.2.1]
  constructor
  · rintro ⟨x,h,ok⟩
    have eq := unique _ _ _ h p
    subst x
    exact ok
  · exact fun h => ⟨o,p,h⟩

open BookClaimMutualTie
def decidePair := decideOrder (report initialBook (day 20) (day 20) two)
def pair := [amount,bothWays "left" 19]

theorem examples :
    decidePair [] pair = .disputed ∧
    decidePair [("amount","both")] pair = .agreed (.balances [28,0]) ∧
    decidePair [("both","amount")] pair = .agreed (.failed .chronology) ∧
    decidePair [("amount","both"),("both","amount")] pair = .impossible ∧
    decidePair [("amount","left")] pair = .impossible ∧
    decidePair [("amount","both")] (amount :: pair) = .impossible := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookClaimOrderJoint
