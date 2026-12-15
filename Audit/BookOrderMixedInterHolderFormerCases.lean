import Audit.BookOrderMixedInterHolderFormerFixed
import Audit.BookOrderMixedInterTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
namespace NoticeTests
open ChargeTests BookSanctionTests ExamplesPay
open BatchLiabilityTests (seen first)
open BatchSettlementTests (start)
set_option maxHeartbeats 30000000
def day : Moment := ⟨3,0⟩
def mail : Letter String :=
  {deal := "уступка",right := "цена",sender := "К",addressedTo := "Д",namedCreditor := "Н",
   identifiesScope := true,form := .signedPaper,sent := ⟨2,0⟩,delivery := .received day}
def sale : Sale String :=
  {source := ⟨big.payment.payment.first,1000⟩,part := ⟨0,1000⟩,id := 78,
   proposal := {id := "уступка",move := ⟨"цена","Д","К","Н",day⟩,route := .agreement true true},
   letters := [(9,mail)]}
def effect := transfer sale
def arrive := arrival 9 day
def paid := point big
def outcome (wrong applied left : Nat) (z : Record String) :=
  BatchPayments.sum amount z.wrong == wrong && z.out.applied "А" == applied &&
    (z.out.remaining sale.source.target seen).toOption == some left

def scenario (d : Sale String) (x y z : Event) (test : Record String → Bool) :=
  certain d [first] seen start [big] test (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun k : Fin 3 =>
      match k with
      | 0 => prior x y
      | 1 => prior y z
      | _ => prior z decl) [()] [0,1,2]

def arrangeEvents (r : Relation) : List Event → Relation
  | [] => r
  | x :: xs => arrangeEvents (prioritize [(x,x)] r) xs

theorem orderedEvents (r : Relation) (ok : Linear r) (xs : List Event) :
    Linear (arrangeEvents r xs) := by
  induction xs generalizing r with
  | nil => exact ok
  | cons x _ ih => exact ih _ (priority_linear [(x,x)] r ok)


def legal (xs : List Event) := clocked (arrangeEvents (clocked numeric) xs)
theorem chronology (xs : List Event) : chronological (legal xs) :=
  Sales.Timed.OrderAudit.Timeline.ordered (orderedEvents _ fallback _)

def trial (d : Sale String) (ps : Queue String) (es : List Event) (test : Record String → Bool) :=
  fixed d [first] seen start ps (legal es) test
def withMail (n : Letter String) := {sale with letters := [(9,n)]}
def paper : Nat × Proof String :=
  (12,⟨"уступка","цена","К","Н","Д","К",.assignorConfirmation,day,true⟩)

def incomplete (d : Sale String) (test : Record String → Bool) :=
  certain d [first] seen start [big] test (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun k : Bool =>
      if k then prior effect paid else prior paid decl) [()] [true,false]

end NoticeTests
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
