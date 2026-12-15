import Audit.BookFiling
namespace Obligations.Audit.BookFiling
open Consistency Composition Paragraphs RegistryIdentity BookReadings SuretyConsistency
open Surety (Moment PaymentSplit splitPayment)

variable (c : Case)

def low := min c.payment.afterDebtor c.lower
def high := min c.payment.afterDebtor (c.upper + c.concurrent)
def credited := min c.payment.cash c.payment.afterDebtor

theorem filing_read (n : Nat) :
    Witness filingModel (filed c) n ↔ low c ≤ n ∧ n ≤ high c := by
  constructor
  · exact fun h => h.1
  intro bounds
  refine ⟨bounds,?_⟩
  intro _ _ f rule
  cases f with
  | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ bounds
  | atLeast k => exact Nat.le_trans rule bounds.1
  | atMost k => exact Nat.le_trans bounds.2 rule
  | unresolved => trivial

theorem payment_read (v : PaymentSplit) :
    Witness repeatModel (paid c) v ↔ v = split c := by
  constructor
  · exact fun w => (repeat_iff _ c.ordered _).mp w.1
  rintro rfl
  obtain ⟨x,h⟩ := repeat_realizable (paid c) c.ordered
  have eq : x = split c := (repeat_iff _ c.ordered _).mp h.1
  exact eq ▸ h

def sheet (n : Nat) : Field → Nat
  | .credit => credited c
  | .excess => c.payment.cash - credited c
  | .filedAmount => n
  | .remaining => n - c.payment.cash

def possible (r : Profile) (o : Field → Nat) :=
  ∃ x, Witness (registry (refs c) (plan c) (fun _ => True)) (assess (input c) r) (o,x)

def allowed (n : Nat) := max (low c) (credited c) ≤ n ∧ n ≤ high c

theorem extract (r : Profile) (o : Field → Nat) (ok : possible c r o) :
    ∃ n, allowed c n ∧ o = sheet c n := by
  obtain ⟨x,w⟩ := ok
  have all := RegistryIdentity.extract (refs c) (book c) _ _ (o,x) w
  obtain ⟨u,h,read⟩ := all (index (refs c) .repeatPayment) ⟨_,rfl,rfl⟩
  obtain ⟨n,k,line⟩ := all (index (refs c) .amount) ⟨_,rfl,rfl⟩
  have amount := line .amount rfl rfl
  have rest := line .net rfl rfl
  have pay := read .repeatPayment rfl rfl
  change PaymentSplit at u
  change Nat at n
  have eq := (payment_read c u).mp h
  subst u
  obtain ⟨lo,hi⟩ := (filing_read c n).mp k
  have one : o .credit = credited c := pay .credit _ rfl
  have other : o .credit = min c.payment.cash n := amount .credit _ rfl
  refine ⟨n,⟨Nat.max_le.mpr ⟨lo,one ▸ other.symm ▸ Nat.min_le_right _ _⟩,hi⟩,?_⟩
  funext field
  cases field
  · exact one
  · exact pay .excess _ rfl
  · exact amount .filedAmount _ rfl
  · exact rest .remaining _ rfl

theorem build (r : Profile) (n : Nat) (ok : allowed c n) : possible c r (sheet c n) := by
  obtain ⟨le,hi⟩ := ok
  obtain ⟨lo,cap⟩ := Nat.max_le.mp le
  have fit : min c.payment.cash n = credited c := by
    unfold high at hi
    unfold credited at *
    omega
  have alloc : ParagraphFields.extendsReport (sheet c n) (allocation (split c)) := by
    rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
  have amount : ParagraphFields.extendsReport (sheet c n) (limit c n) := by
    rintro (_|_|_|_) v h <;> simp [limit] at h <;> subst v <;> simp [sheet,fit]
  have excess : c.payment.cash - credited c = c.payment.cash - n := by omega
  have rest : ParagraphFields.extendsReport (sheet c n) (net c n) := by
    rintro (_|_|_|_) v h <;> simp [net] at h <;> subst v <;> simp [sheet,excess]
  apply (RegistryIdentity.exact (refs c) (book c) _ _ _).mpr
  rintro _ ⟨i,rfl,_⟩
  have wf := (filing_read c n).mpr ⟨lo,hi⟩
  cases i with
  | repeatPayment =>
    refine ⟨split c,(payment_read c _).mpr rfl,?_⟩
    rintro (_|_|_) eq _
    · exact alloc
    · have bad : (11 : Nat) = 10 := congrArg (fun s => (number (refs c) s).2.val) eq
      contradiction
    · have bad : (11 : Nat) = 10 := congrArg (fun s => (number (refs c) s).2.val) eq
      contradiction
  | amount | net =>
    refine ⟨n,wf,?_⟩
    rintro (_|_|_) eq _
    · have bad : (10 : Nat) = 11 := congrArg (fun s => (number (refs c) s).2.val) eq
      contradiction
    · exact amount
    · exact rest

theorem range_exact (r : Profile) (o : Field → Nat) :
    possible c r o ↔ ∃ n, allowed c n ∧ o = sheet c n := by
  refine ⟨extract c r o,?_⟩
  rintro ⟨n,ok,rfl⟩
  exact build c r n ok

end Obligations.Audit.BookFiling
