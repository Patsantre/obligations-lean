import Audit.BookOrderCompactPostingRows
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds

structure InputBook (P : Type) where
  book : Discharge.Book String P
  declarations : List (Setoff.Notice P)
  seen : Moment

variable (b : InputBook P) (r : Setoff.Result P)
def baseRows :=
  (Setoff.sourceBook b.book (b.declarations.eraseDups.map (·.id))).records

def pairs := extract r.entries.reverse r.book.records

def agreesWithBook (ps : List (Pair P)) :=
  rowsOf (baseRows b) ps = r.book.records ∧ ps.map Pair.item = r.entries.reverse ∧
  ∀ p ∈ ps, linked p

theorem unique (ps : List (Pair P)) (h : agreesWithBook b r ps) : pairs r = ps := by
  rw [pairs,← h.1,← h.2.1,inverse]

theorem exactPairs (h : r.PairedToSource b.book b.declarations) : agreesWithBook b r (pairs r) :=
  readRows h

def read := (Setoff.evaluate b.book b.declarations b.seen).map pairs

theorem read_exact (ps : List (Pair P)) :
    read b = .ok ps ↔ ∃ out, Setoff.evaluate b.book b.declarations b.seen = .ok out ∧
      out.asOf = b.seen ∧ agreesWithBook b out ps := by
  constructor
  · intro h
    unfold read at h
    cases run : Setoff.evaluate b.book b.declarations b.seen with
    | error err => rw [run] at h; contradiction
    | ok out =>
      rw [run] at h
      cases h
      exact ⟨out,rfl,Setoff.evaluate_dated _ _ _ _ run,exactPairs _ _ (Setoff.evaluate_paired _ _ _ _ run)⟩
  rintro ⟨out,run,_,h⟩
  rw [read,run,← unique b out ps h]
  rfl

def verifyRows (xs : List (Row P)) :=
  match read b with
  | .error e => Except.error e
  | .ok ps => Except.ok (decide (rowsOf (baseRows b) ps = xs))

theorem verified (xs : List (Row P)) : verifyRows b xs = .ok true ↔
    ∃ out, Setoff.evaluate b.book b.declarations b.seen = .ok out ∧ out.book.records = xs := by
  constructor
  · intro h
    unfold verifyRows at h
    cases e : read b with
    | error err => rw [e] at h; contradiction
    | ok ps =>
      obtain ⟨out,run,_,ok⟩ := (read_exact ..).mp e
      simp only [e,Except.ok.injEq,decide_eq_true_eq,ok.1] at h
      exact ⟨out,run,h⟩
  rintro ⟨out,run,rfl⟩
  have ok := exactPairs b out (Setoff.evaluate_paired _ _ _ _ run)
  have readOk := (read_exact b (pairs out)).mpr ⟨out,run,Setoff.evaluate_dated _ _ _ _ run,ok⟩
  simp [verifyRows,readOk,ok.1]

end Posting
end History
end Obligations.Audit.FiniteConsistency
