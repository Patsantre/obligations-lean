import Audit.BookReceiveRegisterCore
namespace Obligations.Audit.BookReceiveRegister
open ProperRecipient RecipientPayment RecipientConsistency BookReceipt
open Consistency Composition BookFill.ChargeTests
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem inBoth (x : Nat) (l r : List Nat) : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,or_assoc]

def events (v : Version) : List Nat :=
  0 :: v.route.cash.day :: (v.route.receipts.map AmountOnDay.day ++
    (v.request.toList ++ v.papers.identityProvedOn.toList ++
    v.papers.confirmedByCreditorOn.toList ++ v.papers.notarizedPowerShownOn.toList ++
    v.papers.agreedConfirmationOn.toList))

theorem staticDate (t : Option Nat) (d : Nat) (h : d+1 ∉ t.toList) :
    byDay t (d+1) = byDay t d := by
  cases t with
  | none => rfl
  | some n =>
    simp at h
    have e : n ≤ d+1 ↔ n ≤ d := by omega
    simp [byDay,e]

theorem staticSeen (xs : List AmountOnDay) (d : Nat) (h : d+1 ∉ xs.map AmountOnDay.day) :
    seen (d+1) xs = seen d xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    have e : x.day ≤ d+1 ↔ x.day ≤ d := by omega
    simp [seen,e,ih h.2]

theorem constant (v : Version) (d : Nat) (h : d+1 ∉ events v) :
    entry v (d+1) = entry v d := by
  simp only [events,List.mem_cons,inBoth,not_or] at h
  obtain ⟨_,date,receipts,⟨⟨⟨request,idn⟩,conf⟩,notary⟩,channel⟩ := h
  have t : v.route.cash.day ≤ d+1 ↔ v.route.cash.day ≤ d := by omega
  have b : d+1 < v.route.cash.day ↔ d < v.route.cash.day := by omega
  have w : v.papers.waitExcused (d+1) v.request v.ready =
      v.papers.waitExcused d v.request v.ready := by
    simp only [Presentation.waitExcused,Presentation.proofOutstanding,Presentation.awaitingAuthority,
      staticDate _ _ request,staticDate _ _ idn,staticDate _ _ conf,staticDate _ _ notary,
      staticDate _ _ channel]
  have a : v.papers.mayAskForNotarialProofUnder312_2 (d+1) =
      v.papers.mayAskForNotarialProofUnder312_2 d := by
    apply Bool.eq_iff_iff.mpr
    simp only [BookReceipt.special,staticDate _ _ conf,staticDate _ _ notary]
  simp only [entry,BookReceipt.report,credit,broad,w,a,b,t,staticSeen _ _ receipts]

def agrees (v w : Version) :=
  (events v ++ events w).all fun d => decide (entry v d = entry w d)

theorem agreesExact (v w : Version) : agrees v w = true ↔ entry v = entry w := by
  simp only [agrees,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    funext d
    induction d with
    | zero => exact h 0 (by simp [events])
    | succ d ih =>
      by_cases mem : d+1 ∈ events v ++ events w
      · exact h _ mem
      simp only [inBoth,not_or] at mem
      rw [constant v d mem.1,constant w d mem.2,ih]
  intro e d _
  rw [e]

end Obligations.Audit.BookReceiveRegister
