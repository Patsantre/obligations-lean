import Audit.BookLodgeScaleFactor
namespace Obligations.Audit.BookLodgeScale
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open BookLodgeClaims

def rescale (m : Nat) (f : File) : File :=
  {f with principal := m*f.principal, yield := m*f.yield}

def convert (m : Nat) (r : Result) : Result :=
  ⟨r.phase,units m r.posted,units m r.due,r.incomeTo.map (fun z => (z.1,m*z.2))⟩

theorem magnify (m : Nat) (o : Order) (b a : Amounts) (n : Nat) (h : o.Allows b n a) :
    o.Allows (units m b) (m*n) (units m a) := by
  refine ⟨Nat.mul_le_mul_left m h.1,Nat.mul_le_mul_left m h.2.1,by rw [sumUnits,h.2.2.1],?_⟩
  have rule := h.2.2.2
  cases o with
  | only side => cases side <;> simp_all [units]
  | firstThen side => cases side <;> simp_all [units,Nat.mul_min_mul_left]
  | proportional =>
    change a.first*b.second = a.second*b.first at rule
    change m*a.first*(m*b.second) = m*a.second*(m*b.first)
    calc
      _ = m*m*(a.first*b.second) := by ac_rfl
      _ = m*m*(a.second*b.first) := by rw [rule]
      _ = _ := by ac_rfl

variable (f : File) (p : Pair) (b : Amounts)

theorem refineFile (r : Result) (h : consistent f p b r) (m : Nat) (pos : 0 < m) :
    consistent (rescale m f) p (units m b) (convert m r) := by
  obtain ⟨date,n,⟨o,order,ok⟩,⟨q,run,last,phase,_,_,pay,_⟩,due,_⟩ := h
  have orig := ((effects f q run last).2.1.symm.trans pay)
  rw [phase] at orig
  have good' : good (rescale m f) r.phase := (valid_iff f _).mp ⟨q,run,phase,last⟩
  obtain ⟨t,newRun,s,cut⟩ := (valid_iff ..).mpr good'
  obtain ⟨val,inc,notice,edition⟩ := effects _ t newRun cut
  have restEq : units m r.due = rest (units m b) (units m r.posted) r.phase := by
    rw [due]
    by_cases back : r.phase = .returned <;> simp [units,rest,credited,back,Nat.mul_sub_left_distrib]
  have law := magnify m o b _ _ ok
  refine ⟨date,Nat.mul_pos pos n,⟨o,order,law⟩,⟨t,newRun,cut,s,edition,notice,?_,?_⟩,restEq,rightsOf _⟩
  · rw [inc,s]
    simp only [convert,← orig,rescale]
    cases r.phase <;> rfl
  · rw [val,s]
    change (units m r.due).total + credited r.phase (m*f.principal) = _
    rw [restEq]
    exact conserve _ _ _ _ _ law

theorem composeUnits (m n : Nat) (a : Amounts) : units m (units n a) = units (m*n) a := by
  simp [units,Nat.mul_assoc]

theorem composeFile (m n : Nat) : rescale m (rescale n f) = rescale (m*n) f := by
  simp [rescale,Nat.mul_assoc]

theorem agree (m n : Nat) (hm : 0 < m) (hn : 0 < n) (r u : Result)
    (a : consistent (rescale m f) p (units m b) r)
    (c : consistent (rescale n f) p (units n b) u) :
    convert n r = convert m u := by
  have left := refineFile _ _ _ _ a n hn
  have right := refineFile _ _ _ _ c m hm
  rw [composeFile,composeUnits,Nat.mul_comm n m] at left
  rw [composeFile,composeUnits] at right
  exact Option.some.inj (((compute_iff ..).mpr left).symm.trans ((compute_iff ..).mpr right))

def proper (f : File) := endDate.day < f.lodged ∧ 0 < f.principal ∧ ∃ s, good f s

def available (p : Pair) (b : Amounts) (n m : Nat) :=
  ∃ o, choose p = .ok o ∧ n ≤ capacity b o ∧ factor b n o ∣ m

theorem criterion (m : Nat) (hm : 0 < m) :
    (∃ r, consistent (rescale m f) p (units m b) r) ↔ proper f ∧ available p b f.principal m := by
  rw [canCompute]
  constructor
  · rintro ⟨d,pos,t,⟨o,h,a⟩⟩
    have n : 0 < f.principal := by
      by_cases z : f.principal = 0
      · simp [rescale,z] at pos
      exact Nat.pos_of_ne_zero z
    exact ⟨⟨d,n,t⟩,o,h,(representable m b f.principal o hm n).mp a⟩
  rintro ⟨⟨d,n,t⟩,o,h,a⟩
  exact ⟨d,Nat.mul_pos hm n,t,o,h,(representable m b f.principal o hm n).mpr a⟩

end Obligations.Audit.BookLodgeScale
