import Audit.BookPaymentTrace

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)

variable (c : Contract) (h : Horizon) (start : Moment) (b : Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)

theorem checked :
    h.known.before h.cut = false ∧ h.cut.before start = false ∧
    Linked h start b rs ∧ rs.map receipt = (visible h xs).map (event c h) := by
  unfold compile at ok
  split at ok
  · contradiction
  · rename_i e
    simp at e
    exact ⟨e.1,e.2,linked _ _ _ _ _ _ ok⟩

def rows (rs : List Record) (j : Fin rs.length) := rs.get j
def date : Assessment Unit Unit := ⟨(),h.cut,h.known,()⟩

theorem in_scope : scope (rows rs) (date h) := by
  obtain ⟨clock,_,l,_⟩ := checked _ _ _ _ _ _ ok
  have one (j : Fin rs.length) := clocks h clock start b rs l (rows rs j) (List.get_mem rs j.val j.isLt)
  refine ⟨fun j => (one j).2.2,clock,fun j => ⟨(one j).1,?_⟩⟩
  change h.known.before (rows rs j).file.known = false
  rw [(one j).2.1]
  simp [Moment.before]

variable {K P : Type} [DecidableEq K] [DecidableEq P]
  (key : Side → Discharge.Target K P) (episode : K)

def distinct := key .first ≠ key .second ∧
    (key .first).debtor = (key .second).debtor ∧
    (key .first).creditor = (key .second).creditor

def journal : Assessment (PaymentHistoryConsistency.History K P) Unit :=
  ⟨⟨b,(visible h xs).map (event c h),key,episode,start⟩,h.cut,h.known,()⟩

theorem history (different : distinct key) :
    Witness (PaymentHistoryConsistency.model K P) (journal c h start b xs key episode)
      (finish (initial b) rs,key) := by
  obtain ⟨clock,opened,l,eq⟩ := checked _ _ _ _ _ _ ok
  have tr := trace h clock start b rs l (initial b) rfl
  have ord := ordered h start b rs l
  rw [eq] at tr ord
  have valid : (PaymentHistoryConsistency.model K P).admissible (journal c h start b xs key episode) :=
    ⟨different.1,different.2.1,different.2.2,ord,clock,opened,tr.representable_inputs clock⟩
  obtain ⟨⟨acc,id⟩,w,u⟩ := PaymentHistoryConsistency.payment_history_with_all_receipts _ valid
  have accEq : acc = finish (initial b) rs := u.unique tr
  have idEq : id = key := w.1.1
  subst acc id
  exact w

end Obligations.Audit.BookPayments
