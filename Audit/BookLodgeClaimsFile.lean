import Audit.BookLodgeClaimsOrder
namespace Obligations.Audit.BookLodgeClaims
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)

structure Result where
  phase : Stage
  posted : Amounts
  due : Amounts
  incomeTo : Option (Payee × Nat)

def rest (b y : Amounts) (s : Stage) : Amounts :=
  ⟨b.first - credited s y.first,b.second - credited s y.second⟩

def recordOf (b : Amounts) : Recovery Unit := ⟨some (),b.first,(),b.second⟩
def obligations (b : Amounts) :=
  (recordOf b).duties "П" "Ф" (fun i n => (i,n))

def rights (b : Amounts) :=
  ∀ who against act,
    ((∃ o, (obligations b).1 = some o ∧ o.MatchesClaim who against act) ↔
      b.first ≠ 0 ∧ who = "Ф" ∧ against = "П" ∧ act = .perform ((),b.first)) ∧
    ((∃ o, (obligations b).2 = some o ∧ o.MatchesClaim who against act) ↔
      b.second ≠ 0 ∧ who = "Ф" ∧ against = "П" ∧ act = .perform ((),b.second))

theorem rightsOf (b : Amounts) : rights b := by
  intro who against act
  by_cases a : b.first = 0 <;> by_cases c : b.second = 0 <;>
    simp [obligations,recordOf,Recovery.duties,Money.paymentDuty,Obligation.MatchesClaim,a,c]

variable (f : File) (p : Pair) (b : Amounts)

def compute : Option Result := do
  if f.lodged ≤ endDate.day || f.principal == 0 then none else
    let q ← calculate f
    if f.asOf < q.lastDay then none else
      let y ← post p b f.principal
      return ⟨state q,y,rest b y (state q),q.incomePaidTo f.asOf f.yield .sarbashProposal⟩

def consistent (r : Result) :=
  endDate.day < f.lodged ∧ 0 < f.principal ∧
  (∃ o, choose p = .ok o ∧ o.Allows b f.principal r.posted) ∧
  (∃ q, calculate f = some q ∧ q.lastDay ≤ f.asOf ∧ state q = r.phase ∧
    q.edition = .book2016 ∧ (q.notified = true ↔ notified f.events) ∧
    q.incomePaidTo f.asOf f.yield .sarbashProposal = r.incomeTo ∧
    r.due.total + q.credited f.asOf = b.total) ∧
  r.due = rest b r.posted r.phase ∧ rights r.due

theorem conserve (o : Order) (n : Nat) (y : Amounts) (s : Stage) (ok : o.Allows b n y) :
    (rest b y s).total + credited s n = b.total := by
  obtain ⟨a,c,h,_⟩ := ok
  by_cases r : s = .returned <;> simp [rest,credited,r,Amounts.total] at * <;> omega

theorem compute_iff (r : Result) : compute f p b = some r ↔ consistent f p b r := by
  constructor
  · unfold compute
    split
    · simp
    rename_i guard
    simp at guard
    cases run : calculate f with
    | none => simp
    | some q =>
      by_cases cut : f.asOf < q.lastDay
      · simp [cut]
      have last := Nat.le_of_not_lt cut
      cases alloc : post p b f.principal with
      | none => simp [cut,alloc]
      | some y =>
        intro eq
        have eq' : Result.mk (state q) y (rest b y (state q))
            (q.incomePaidTo f.asOf f.yield .sarbashProposal) = r := by simpa [cut,alloc] using eq
        subst r
        obtain ⟨o,h,a⟩ := (post_iff ..).mp alloc
        obtain ⟨credit,_,notify,edition⟩ := effects f q run last
        refine ⟨guard.1,Nat.pos_of_ne_zero guard.2,⟨o,h,a⟩,
          ⟨q,run,last,rfl,edition,notify,rfl,?_⟩,rfl,rightsOf _⟩
        rw [credit]
        exact conserve b o _ _ _ a
  rintro ⟨date,pos,alloc,⟨q,run,last,phase,_,_,pay,_⟩,due,_⟩
  have postOk := (post_iff ..).mpr alloc
  cases r
  simp only at phase pay due postOk
  simp [compute,Nat.not_le_of_lt date,Nat.ne_of_gt pos,run,Nat.not_lt_of_le last,postOk,phase,pay,← due]

def admissible :=
  endDate.day < f.lodged ∧ 0 < f.principal ∧ (∃ s, good f s) ∧ possible p b f.principal

theorem canCompute : (∃ r, consistent f p b r) ↔ admissible f p b := by
  constructor
  · rintro ⟨r,date,pos,⟨o,h,a⟩,⟨q,run,last,eq,_⟩,_⟩
    exact ⟨date,pos,⟨_,(valid_iff ..).mp ⟨q,run,eq,last⟩⟩,
      ⟨o,h,(exactOrder ..).mp ⟨_,a⟩⟩⟩
  rintro ⟨date,pos,⟨s,t⟩,h⟩
  obtain ⟨q,run,_,last⟩ := (valid_iff ..).mpr t
  obtain ⟨y,ok⟩ := (possible_iff ..).mpr h
  simp only [← compute_iff]
  simp [compute,Nat.not_le_of_lt date,Nat.ne_of_gt pos,run,Nat.not_lt_of_le last,ok]

end Obligations.Audit.BookLodgeClaims
