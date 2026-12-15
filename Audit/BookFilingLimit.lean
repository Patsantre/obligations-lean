import Audit.BookFilingPins
namespace Obligations.Audit.BookFiling
open Consistency Composition Paragraphs RegistryIdentity BookReadings SuretyConsistency
open Surety (Moment PaymentSplit splitPayment)

variable (c : Case) (n : Nat)

def withheld := credited c - n

def adjusted (x : PaymentSplit) : Field → Option Nat
  | .credit => some (min x.creditedFromSurety n)
  | .excess => some (x.excess + (x.creditedFromSurety - n))
  | _ => none

def capped : Plan (refs c) Unit Field (fun _ => Nat) :=
  {plan c with
   write := by
      intro i
      cases i
      · exact adjusted n
      · exact limit c
      · exact net c}

def actual : Field → Nat
  | .credit => min c.payment.cash n
  | .excess => c.payment.cash - n
  | .filedAmount => n
  | .remaining => n - c.payment.cash

def accounts (r : Profile) (o : Field → Nat) :=
  o .filedAmount = n ∧ ∃ x,
    Witness (registry (refs c) (capped c n) (fun _ => True)) (assess (input c) r) (o,x)

theorem accounts_exact (r : Profile) (o : Field → Nat) :
    accounts c n r o ↔ low c ≤ n ∧ n ≤ high c ∧ o = actual c n := by
  constructor
  · rintro ⟨eq,x,w⟩
    have all := RegistryIdentity.extract (refs c) (data _ (capped c n)) _ _ (o,x) w
    obtain ⟨y,k,line⟩ := all (index (refs c) .amount) ⟨_,rfl,rfl⟩
    have amount := line .amount rfl rfl
    have rest := line .net rfl rfl
    change Nat at y
    have same : o .filedAmount = y := amount .filedAmount _ rfl
    have yn : y = n := same.symm.trans eq
    clear same
    subst y
    obtain ⟨lo,hi⟩ := (filing_read c n).mp k
    refine ⟨lo,hi,?_⟩
    funext field
    cases field
    · exact amount .credit _ rfl
    · exact rest .excess _ rfl
    · exact eq
    · exact rest .remaining _ rfl
  · rintro ⟨lo,hi,rfl⟩
    have fits : ParagraphFields.extendsReport (actual c n) (adjusted n (split c)) := by
      unfold high at hi
      rintro (_|_|_|_) v h <;> simp [adjusted,split,splitPayment,actual] at h ⊢ <;> omega
    have amount : ParagraphFields.extendsReport (actual c n) (limit c n) := by
      rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
    have rest : ParagraphFields.extendsReport (actual c n) (net c n) := by
      rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
    refine ⟨rfl,(RegistryIdentity.exact (refs c) (data _ (capped c n)) _ _ _).mpr ?_⟩
    rintro _ ⟨i,rfl,_⟩
    have wf := (filing_read c n).mpr ⟨lo,hi⟩
    cases i with
    | repeatPayment =>
      refine ⟨split c,(payment_read c _).mpr rfl,?_⟩
      rintro (_|_|_) eq _
      · exact fits
      all_goals
        have bad : (11 : Nat) = 10 := congrArg (fun s => (number (refs c) s).2.val) eq
        contradiction
    | amount | net =>
      refine ⟨n,wf,?_⟩
      rintro (_|_|_) eq _
      · have bad : (10 : Nat) = 11 := congrArg (fun s => (number (refs c) s).2.val) eq
        contradiction
      · exact amount
      · exact rest

theorem conservation (r : Profile) (o : Field → Nat) (w : accounts c n r o) :
    o .credit + o .remaining = n ∧
    o .credit + o .excess = c.payment.cash ∧
    o .excess = (split c).repeated + (c.payment.cash - c.payment.beforeDebtor) + withheld c n ∧
    (o = sheet c n ↔ withheld c n = 0) := by
  obtain ⟨_,hi,rfl⟩ := (accounts_exact ..).mp w
  have ordered := c.ordered
  unfold high at hi
  refine ⟨?_,?_,?_,?_⟩
  · simp [actual]; omega
  · simp [actual]; omega
  · simp [actual,split,splitPayment,withheld,credited]; omega
  · constructor
    · intro same
      have eq := congrFun same Field.credit
      simp [actual,sheet] at eq
      unfold withheld
      omega
    · intro zero
      unfold withheld credited at zero
      funext k
      cases k <;> simp [actual,sheet,credited] <;> omega

end Obligations.Audit.BookFiling
