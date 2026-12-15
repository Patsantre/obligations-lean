import Audit.BatchSettlement

namespace Obligations.Audit.BatchPaymentDomain
open Consistency Composition PaymentAllocation PaymentDischargeConsistency
open BatchPayments BatchSettlement BatchIdentityFields
open Surety (Moment)
variable {I P : Type} [DecidableEq P]
variable (cut known : Moment) (b : State P) (ps : List (Payment P))

/-- Достаточное условие на исходные остатки. При пропорции допускаем
нулевую сумму или сумму, покрывающую оба начальных остатка. -/
def sufficient := ∀ p ∈ ps, ∃ x y k, b p.first = some x ∧ b p.second = some y ∧
  p.facts.order cut.day = .ok k ∧ (k = .proportional → p.cash = 0 ∨ x + y ≤ p.cash)

theorem fits (p : Payment P) (x y : Nat) (k : Order) (clock : known.before cut = false)
    (bound : k = .proportional → p.cash = 0 ∨ x+y ≤ p.cash) :
    settlement.admissible (assessment cut known p x y k) := by
  refine ⟨clock,?_⟩
  change PaymentConsistency.History.feasible
    ⟨⟨x,y⟩,min p.cash (room k ⟨x,y⟩),k⟩
  cases k with
  | only side =>
    cases side <;> simp [PaymentConsistency.History.feasible,room,Amounts.total] <;> omega
  | firstThen side =>
    exact ⟨Nat.min_le_right ..,trivial⟩
  | proportional =>
    refine ⟨Nat.min_le_right ..,?_⟩
    change (x+y ∣ min p.cash (x+y) * x) ∧ (x+y ∣ min p.cash (x+y) * y)
    rcases bound rfl with zero | covers
    · simp [zero]; exact ⟨0,by simp⟩
    · rw [Nat.min_eq_right covers]
      exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩

theorem smaller (p : Payment P) (r : Answer) (ok : step cut known b p r)
    (k : Debt P) (x : Nat) (read : b k = some x) :
    ∃ y, update b p r k = some y ∧ y ≤ x := by
  have eq := restore _ _ _ _ _ ok k
  rw [read] at eq
  cases e : update b p r k with
  | none => rw [e] at eq; contradiction
  | some y =>
    rw [e] at eq
    have sum : y + applied p r k = x := Option.some.inj eq
    exact ⟨y,rfl,by omega⟩

theorem total (clock : known.before cut = false) (facts : sufficient cut b ps) :
    ∃ rs, trace cut known b ps rs := by
  induction ps generalizing b with
  | nil => exact ⟨[],trivial⟩
  | cons p tail ih =>
    obtain ⟨x,y,k,f,g,o,cap⟩ := facts p (.head _)
    obtain ⟨r,w,_⟩ := combined_covers_payment _ (fits cut known p x y k clock cap)
    have h : step cut known b p r := ⟨_,_,_,f,g,o,w⟩
    have next : sufficient cut (update b p r) tail := by
      intro q mem
      obtain ⟨u,v,t,a,c,d,limit⟩ := facts q (.tail _ mem)
      obtain ⟨m,left,small⟩ := smaller _ _ _ _ _ h _ _ a
      obtain ⟨n,right,less⟩ := smaller _ _ _ _ _ h _ _ c
      refine ⟨m,n,t,left,right,d,fun eq => ?_⟩
      exact (limit eq).imp_right (Nat.le_trans (Nat.add_le_add small less))
    obtain ⟨rs,path⟩ := ih _ next
    exact ⟨r :: rs,h,path⟩

variable (s : Archive P) (req : I → Request P) (a : Assessment (BatchParagraphs.Input P) Unit)

theorem extend (valid : (BatchFields.model (queries s req) cut).admissible a)
    (clock : a.knownThrough.before cut = false)
    (facts : ∀ l, Setoff.evaluate a.history.1 a.history.2 a.knownThrough = .ok l →
      sufficient cut (opening cut a.knownThrough l) ps) :
    ∃ x, Witness (BatchSettlement.model s req cut ps) a x := by
  obtain ⟨x,w⟩ := BatchIdentityFields.realizable s req cut a valid
  obtain ⟨rs,path⟩ := total _ _ _ _ clock (facts x.1.ledger w.1.1.1.1)
  exact ⟨(x,rs),(BatchSettlement.exact s req cut ps a x rs).mpr ⟨w,path⟩⟩

theorem exists_iff (valid : (BatchFields.model (queries s req) cut).admissible a)
    (clock : a.knownThrough.before cut = false) :
    (∃ x, Witness (BatchSettlement.model s req cut ps) a x) ↔ ready cut ps a := by
  constructor
  · rintro ⟨⟨x,rs⟩,h⟩
    obtain ⟨base,runOk⟩ := (computed s req cut ps a x rs clock).mp h
    refine ⟨clock,x.1.ledger,base.1.1.1.1,?_⟩
    rw [runOk]
    rfl
  · exact fun h => BatchSettlement.realizable s req cut ps a ⟨valid,h⟩

theorem paragraphs (x : Base I P) (rs : List Answer)
    (h : Witness (BatchSettlement.model s req cut ps) a (x,rs))
    (p : Payment P) (n : Nat) (item : ps.get? n = some p) :
    let prior := finish (opening cut a.knownThrough x.1.ledger) (ps.take n) (rs.take n)
    ∃ r u v k, rs.get? n = some r ∧ prior p.first = some u ∧ prior p.second = some v ∧
      p.facts.order cut.day = .ok k ∧
      let date := assessment cut a.knownThrough p u v k
      Witness PaymentConsistency.distribution (forDistribution date) r.1 ∧
      Witness settlement date r.2 ∧ reconciled date r.1 r.2 := by
  obtain ⟨r,index,u,v,k,first,second,order,w⟩ :=
    at_index _ _ _ p _ _ ((BatchSettlement.exact ..).mp h).2 n item
  exact ⟨r,u,v,k,index,first,second,order,(Composition.witness_iff ..).mp w⟩

end Obligations.Audit.BatchPaymentDomain
