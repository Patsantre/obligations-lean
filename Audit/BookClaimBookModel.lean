import Audit.BookClaimBookDates
namespace Obligations.Audit.BookClaimBookModel
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open BookClaimBook BookClaimBookParts BookClaimBookDates
open Consistency

theorem realizable (k z : Nat) (le : z ≤ k*29) :
    data.run k z [late k z] := by
  apply (data.run_iff ..).mpr
  refine ⟨⟨?_,le⟩,?_,trivial⟩
  · change k*0 ≤ z
    simp
  refine ⟨.proportional,rfl,?_,?_⟩
  · let a := k*290-k*30+z-k*29
    let b := k*100-k*10
    change 231*k+z ≤ a ∧ 90*k ≤ b ∧ 231*k+z+90*k = min (k*351) (a+b) ∧
      (231*k+z)*b = 90*k*a
    have p : a = 231*k+z := by dsimp [a]; omega
    have q : b = 90*k := by dsimp [b]; omega
    rw [p,q,Nat.mul_comm (90*k) (231*k+z)]
    exact ⟨Nat.le_refl _,Nat.le_refl _,by omega,rfl⟩
  · change 231*k+z+90*k+(30*k-z) = k*351
    omega

structure Input where
  k : Nat
  z : Nat
  s : Timing
  law : Option Bool
  pact : Option Bool

abbrev View := Assessment Input Unit
abbrev Result := Trial data × Setoff.Result String

inductive Rule where | payment | transfer | timing | conservation
inductive Claim where | old | price | buyer | applied | spare
inductive Finding where | amount (n : Nat) | positive

def valid (v : View) :=
  v.cut = day 20 ∧ v.knownThrough = day 20 ∧ 0 < v.history.k ∧ v.history.z ≤ v.history.k*29

def possible (v : View) (o : Result) :=
  let i := v.history
  let x := file i.k i.z i.s i.law i.pact
  o.1.k = i.k ∧ o.1.z = i.z ∧ post x .sarbash2016 = .ok o.2 ∧
  BookStrict.lawful x o.2 ∧ o.2.book.records = rows i.k i.z ∧
  partition i.k i.z (o.2.applied "n")

def derives (v : View) : Rule → Claim → Finding → Prop
  | .payment,.old,f | .payment,.price,f => f = .amount 0
  | .payment,.spare,f => f = .amount (351*v.history.k-(231*v.history.k+v.history.z+90*v.history.k))
  | .transfer,.buyer,f => f = .amount (30*v.history.k-v.history.z)
  | .timing,.applied,f => f = .amount 0
  | .conservation,.buyer,f => f = .positive
  | _,_,_ => False

def value (o : Result) : Claim → Nat
  | .old => o.1.last.held.first
  | .price => o.1.last.held.second
  | .buyer => o.1.last.acquired-o.2.applied "n"
  | .applied => o.2.applied "n"
  | .spare => (BookClaimJournal.sums o.1.ys).spare

def satisfies (o : Result) (c : Claim) : Finding → Prop
  | .amount n => value o c = n
  | .positive => 0 < value o c

def model : Model Input Unit Rule Claim Finding Result :=
  ⟨valid,possible,derives,satisfies,fun _ c => c = .buyer ∨ c = .applied ∨ c = .spare⟩

theorem existsResult (v : View) (h : valid v) : ∃ o, possible v o := by
  let i := v.history
  let t : Trial data := ⟨i.k,i.z,[late i.k i.z],h.2.2.1,realizable _ _ h.2.2.2⟩
  let x := file i.k i.z i.s i.law i.pact
  have p : post x .sarbash2016 = .ok x.prior := strict ..
  exact ⟨(t,x.prior),rfl,rfl,p,preserved _ _ _ _ _ _ _ p,rfl,(safe t 0 (Nat.zero_le _)).1⟩

theorem every (v : View) (o : Result) (h : possible v o) :
    ∀ n c f, derives v n c f → satisfies o c f := by
  obtain ⟨a,b,p,_⟩ := h
  rw [strict] at p
  have app : o.2.applied "n" = 0 := by rw [← Except.ok.inj p];rfl
  obtain ⟨x,y,z,le⟩ := balances o.1
  have pos := o.1.pos
  have spare : (BookClaimJournal.sums o.1.ys).spare = 30*o.1.k-o.1.z := by
    rw [exactLine]
    rfl
  intro n c f
  cases n <;> cases c <;> simp only [derives] <;> intro g <;> first | contradiction | subst f
  all_goals simp only [satisfies,value,app,x,y,z,spare] <;> omega

theorem joint : JointlyRealizable model := by
  intro v h
  obtain ⟨o,p⟩ := existsResult v h
  exact ⟨o,p,every v o p⟩

theorem compatible : Compatible model := joint_implies_compatible _ joint

theorem unique (v : View) (o r : Result) (p : possible v o) (q : possible v r) : o = r := by
  have bk : o.2 = r.2 := Except.ok.inj (p.2.2.1.symm.trans q.2.2.1)
  have k := p.1.trans q.1.symm
  have z := p.2.1.trans q.2.1.symm
  have ys : o.1.ys = r.1.ys := by rw [exactLine,exactLine,k,z]
  rcases o with ⟨⟨a,b,c,_,_⟩,x⟩
  rcases r with ⟨⟨d,e,f,_,_⟩,y⟩
  dsimp only at k z ys bk
  subst d e f y
  rfl

theorem exactDomain (i : Input) :
    (∃ o, possible ⟨i,day 20,day 20,()⟩ o) ↔ 0 < i.k ∧ i.z ≤ i.k*29 := by
  constructor
  · rintro ⟨o,h⟩
    have a : o.1.k = i.k := h.1
    have b : o.1.z = i.z := h.2.1
    rw [← a,← b]
    exact ⟨o.1.pos,(balances o.1).2.2.2⟩
  · exact fun h => existsResult _ ⟨rfl,rfl,h⟩

end Obligations.Audit.BookClaimBookModel
