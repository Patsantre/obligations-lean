import Audit.BookFunding

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I T A K P : Type} [DecidableEq I] [DecidableEq K] [DecidableEq P]
open ActFunding ActPaymentModel ActPayments
variable (resolve : A → I) (ws : List (Wire K P A))
  (b : Assessment (Files K P I T) Profile)

variable (i : I) (t : T) (out : Answers K I T)
  (w : Witness (fundedModel resolve ws T) b out)

def postingAt (v : ActPayments.Amounts) :=
  let a := applyReading (review b)
  let d := date (dates a i t)
  let p := funded resolve a ws i t
  v.cash = p ∧
  Witness distribution.model (SettlementPaths.pay v.opening d (min p v.opening))
    (SettlementPaths.shares v.opening p) ∧
  Witness discharge.model (SettlementPaths.pay v.opening d p)
    (SettlementPaths.settled v.opening p)

theorem registered_posting (v : ActPayments.Amounts) (hit : (out i).2 t = some v) :
    postingAt resolve ws b i t v := by
  let a := applyReading (review b)
  have pay : v.cash = funded resolve a ws i t := w.1.2.1 i t v hit
  have row : validRow (file a i t) (dates a i t) (result a i t out) ((out i).2 t) :=
    w.2 .posting (i,t) _ rfl
  rw [hit] at row
  obtain ⟨_,_,_,_,_,p,_⟩ := row.2
  unfold postingAt
  dsimp only
  rw [← pay]
  exact ⟨rfl,p⟩

theorem book_no_number (valid : (fundedModel resolve ws T).admissible b)
    (r : b.reading = sarbash) (m : minimum (review b) i) :
    (result (applyReading (review b)) i t out).choice = none ∧ (out i).2 t = none ∧
    ∀ k, ledger ((out i).2 t) k = none :=
  ActFunding.book resolve ws (review b) i t valid out w
    (by change minimumRule b.reading = _; rw [r]; rfl) m

theorem aggregate (aliases : List A) (atTime : I → T) (unit : K) :
    let a := applyReading (review b)
    ReturnCapacity.sum (inUnit a unit (spent atTime out)) (casesOf resolve aliases) ≤
      ReturnCapacity.sum (ceiling unit) (wires a ws) :=
  ActFunding.total resolve ws (applyReading (review b)) out w aliases atTime unit

end Obligations.Audit.BookReadings
