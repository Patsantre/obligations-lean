import Audit.BookFilingJoint
namespace Obligations.Audit.BookFiling
open Consistency Composition Paragraphs RegistryIdentity BookReadings SuretyConsistency
open Surety (Moment PaymentSplit splitPayment)

variable (c : Case) (r : Profile)

theorem ordered : low c ≤ high c := by
  have bound := c.bounds
  unfold low high
  omega

theorem certificate_exact :
    BookPins.certificate (refs c) (book c) (assess (input c) r) ↔
      credited c ≤ c.upper + c.concurrent := by
  rw [BookPins.certificate_iff _ _ _ (fun _ => True) (fun _ => 0) (valid c r)]
  constructor
  · rintro ⟨⟨o,x⟩,w⟩
    obtain ⟨n,⟨le,hi⟩,_⟩ := extract c r o ⟨x,w⟩
    exact Nat.le_trans (Nat.max_le.mp le).2 (Nat.le_trans hi (Nat.min_le_right ..))
  · intro enough
    have le : credited c ≤ high c := Nat.le_min.mpr ⟨Nat.min_le_right ..,enough⟩
    obtain ⟨x,w⟩ := build c r (high c) ⟨Nat.max_le.mpr ⟨ordered c,le⟩,Nat.le_refl _⟩
    exact ⟨(_,x),w⟩

theorem works_exact :
    works (refs c) (plan c) (fun b => b = input c) r ↔
      credited c ≤ c.upper + c.concurrent := by
  rw [BookPins.works_exact _ _ _ _ (fun _ => 0)]
  constructor
  · intro h
    exact (certificate_exact ..).mp (h _ rfl).2
  · rintro h b rfl
    exact ⟨valid c r,(certificate_exact ..).mpr h⟩

theorem range_open (gap : low c < high c) :
    BookPins.agrees (refs c) (book c) (assess (input c) r) := by
  have lo := (filing_read c _).mpr ⟨Nat.le_refl _,ordered c⟩
  have hi := (filing_read c _).mpr ⟨ordered c,Nat.le_refl _⟩
  have forced (k) (v : Nat) (pin : BookPins.pinned (refs c) (book c) (assess (input c) r) k v) :
      sheet c (high c) k = v := by
    obtain ⟨i,_,all⟩ := pin
    cases i with
    | repeatPayment =>
      have read : allocation (split c) k = some v := all _ ((payment_read ..).mpr rfl)
      cases k <;> first | exact Option.some.inj read | cases read
    | amount =>
      have x : limit c (low c) k = some v := all _ lo
      have y : limit c (high c) k = some v := all _ hi
      cases k <;> simp [limit,sheet] at x y ⊢
      · unfold credited
        have cap : high c ≤ c.payment.afterDebtor := Nat.min_le_left ..
        omega
      · exact y
    | net =>
      have x : net c (low c) k = some v := all _ lo
      have y : net c (high c) k = some v := all _ hi
      cases k <;> simp [net,sheet] at x y ⊢
      · unfold credited
        have cap : high c ≤ c.payment.afterDebtor := Nat.min_le_left ..
        omega
      · exact y
  exact fun k x y px py => (forced k x px).symm.trans (forced k y py)

end Obligations.Audit.BookFiling
