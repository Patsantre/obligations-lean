import Audit.BookNoticeProof
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Origin
variable {a : Archive P} {rows : List (Notice String)}
  (ds : I → Issue a rows sarbash) (f : Policy P)
local notation "S" => applyPolicy (submissions ds) f
local notation "C" => fun i => updated (certified ds f i)
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties S)
namespace Fixed

abbrev Key := Debt String × String
abbrev TermsAt (P : Type) := Nat × String × String × P × Moment × Nat

structure Entry (P : Type) where
  key : Key
  terms : TermsAt P
  pool : Balances
  gross : Nat

def extract (p : ConsecutivePayments String P) (s : Summary String P)
    (m : Resale String P) (o : Order) : Entry P :=
  ⟨(debtOf p,m.deal),(p.suretyPayment.day,m.paymentId,m.receiptId,m.buyer,m.effective,m.quantity),
   Summary.pool p s,total (s.lots.filter (includeAt m.effective o))⟩

def entryOf (b : Record String P) := extract b.source.p b.data b.deal b.order
noncomputable def entries (i : I) := entryOf (certified ds f i)

def compatible (x y : Entry P) :=
  x.terms = y.terms ∧ (x.gross = y.gross ∨
    (x.gross ≤ x.pool.originalCreditor ∧ y.gross ≤ x.pool.originalCreditor))

theorem shared_pool (i j : I)
    (key : (entries ds f i).key = (entries ds f j).key)
    (terms : (entries ds f i).terms = (entries ds f j).terms) :
    (entries ds f i).pool = (entries ds f j).pool := by
  let c := fun k => (certified ds f k).source
  have read (k) : recorded a.journal (c k) :=
    ((ds k).trial.origin _ (selection _ (ds k).trial.valid (f (courtId (ds k).trial.q))).1).payment
  have debt : debtOf (c i).p = debtOf (c j).p := congrArg Prod.fst key
  have day : (c i).p.suretyPayment.day = (c j).p.suretyPayment.day := congrArg Prod.fst terms
  have pay := (facts a.journal c read).1 i j
    ⟨⟨congrArg Prod.fst debt,congrArg Prod.snd debt⟩,day⟩
  have post (k) : (c k).p.post = .ok (certified ds f k).data.base :=
    ((calculate_exact ..).mp (certified ds f k).read).post
  have base := post i
  rw [pay,post j] at base
  change accounts (certified ds f i).data.base (c i).p.suretyPayment.day =
    accounts (certified ds f j).data.base (c j).p.suretyPayment.day
  rw [day,Except.ok.inj base]

end Fixed
end Obligations.Audit.BookFill.Sales.Timed
