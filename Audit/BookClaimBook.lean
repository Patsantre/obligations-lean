import Audit.BookClaimSetoffTests
namespace Obligations.Audit.BookClaimBook
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def main := BookClaimReview.key (BookClaimPortions.bundle link.file)
def price := (source link.file.other).target
def reverseKey : Key := ⟨"counter","money",main.creditor,main.debtor⟩

def duty (key : Key) (n start : Nat) : Discharge.Duty String String :=
  ⟨{schedule := ⟨⟨key.contract,key.duty,"e",key.debtor,key.creditor,day start⟩,
    day start,n,[],[],day 20⟩},true⟩

def part (m : Receipt) (key : Key) (tag : String) (lo hi : Nat) :
    List (Discharge.Record String String) :=
  if lo < hi then [⟨key,toString m.id ++ tag,m.whenPaid,.part ⟨lo,hi⟩,m.proof,
    .performance m.proof m.proof⟩] else []

def rows (k z : Nat) :=
  part r.money main ":a" 0 z ++ part r.money main ":b" (30*k) (59*k-z) ++
  part r.money price ":c" 0 (10*k) ++ part u.money main ":b" (59*k-z) (290*k) ++
  part u.money price ":c" (10*k) (100*k)

def file (k z : Nat) (s : Timing) (law pact : Option Bool) : BookStrict.Input String :=
  let counter := duty reverseKey k (basisDay s)
  let book : Discharge.Book String String := {
    duties := [counter,duty main (290*k) 10,duty price (100*k) 7],records := rows k z}
  let notice : Setoff.Notice String := {
    id := "n",active := {target := reverseKey,subject := .money "R",term := match s with
      | .basis => .onDemand none
      | .maturity => .dated [⟨day 12,k⟩]},
    passive := {target := main,subject := .money "R",term := .dated [⟨day 11,290*k⟩]},
    declarant := main.debtor,recipient := buyer,delivery := .received 20,limit := some k,
    prohibitions := (BookProhibit.notice 12 law pact).prohibitions}
  ⟨book,buyer,⟨day 20,book,[]⟩,⟨0,k⟩,⟨0,30*k⟩,notice,counter,day (basisDay s),day 20⟩

def post (x : BookStrict.Input String) (a : Reading) :=
  BookStrict.recorded x a (some u.money.whenPaid)

theorem retained (k z : Nat) (ids : List String) :
    (Setoff.sourceBook ({duties := [],records := rows k z} : Discharge.Book String String) ids).records =
      rows k z := by
  have app (f : Discharge.Record String String → Bool) (a b : List (Discharge.Record String String)) :
      (a++b).filter f = a.filter f ++ b.filter f := by
    induction a with
    | nil => rfl
    | cons x xs ih => cases e : f x <;> simp [e,ih]
  simp only [Setoff.sourceBook,rows,app]
  unfold part
  repeat' first | rfl | split

theorem preserved (k z : Nat) (s : Timing) (law pact : Option Bool) (a : Reading)
    (out : Setoff.Result String) (h : post (file k z s law pact) a = .ok out) :
    BookStrict.lawful (file k z s law pact) out :=
  AssignedSetoff.boundary_bar (file k z s law pact).book buyer (file k z s law pact).prior
    ⟨0,k⟩ ⟨0,30*k⟩ a (file k z s law pact).notice (file k z s law pact).counter
    (day (basisDay s)) (day 20) (some u.money.whenPaid) ⟨fun _ => rfl,by
      unfold Setoff.Result.PairedToSource
      change Setoff.PairedRecords (Setoff.sourceBook ({duties := [],records := rows k z} : Discharge.Book String String) ["n"]).records (rows k z) []
      rw [retained]
      exact .initial⟩ _ h

def aligned (m : Receipt) (key : Key) :=
  m.payer = key.debtor ∧ m.recipient = key.creditor ∧ m.debt = key.contract ∧
  m.proof.atTime m.whenPaid = some true

theorem identity :
    aligned r.money main ∧ aligned r.money price ∧ aligned u.money main ∧ aligned u.money price ∧
    main ≠ price ∧ r.money.id ≠ u.money.id ∧ r.money.whenPaid = day 11 ∧
    u.money.whenPaid = day 12 ∧ data.n.delivery = .received u.money.whenPaid ∧
    data.buyer = buyer := by
  unfold aligned
  decide

end Obligations.Audit.BookClaimBook
