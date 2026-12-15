import Audit.BookSanctionRange

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : Case K P) (ok : valid q)

theorem unique {x y : Result} (w : Witness (model q) (atDate q) x)
    (v : Witness (model q) (atDate q) y) (same : x.choice = y.choice) : x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  change a = d at same
  subst d
  have l := ((witness_iff ..).mp w).2
  have r := ((witness_iff ..).mp v).2
  have p := l .offset
  have t := r .offset
  have i := l .combined
  have j := r .combined
  cases a with
  | none =>
    simp only [law] at p t i j
    rw [p,t,i,j]
  | some n =>
    simp only [law] at p t i j
    obtain ⟨pair,hp,pw⟩ := p
    obtain ⟨pair',ht,tw⟩ := t
    have eq : pair = pair' := pw.1.1.trans tw.1.1.symm
    rw [hp,ht,eq,i.1,j.1]

def domain : Except (Damages.Issue K) CourtAwardRange.Awards :=
  match q.terms.record with
  | none => .ok (range q)
  | some _ => ((hearing q).readFiled (file q)).map fun n => .interval n n

theorem domain_exact : ∃ bounds, domain q = .ok bounds ∧
    ∀ x, allowed q x ↔ bounds.admits x := by
  cases e : q.terms.record with
  | none => exact ⟨range q,by rw [domain,e],unfiled q ok e⟩
  | some doc =>
    rcases ok.2.2.2.1 with absent|⟨n,read⟩
    · rw [e] at absent
      contradiction
    refine ⟨.interval n n,by rw [domain,e]; simp [read,Except.map],?_⟩
    intro x
    rw [filed q ok e read x]
    cases x with
    | none => simp [CourtAwardRange.Awards.admits]
    | some m => simp [CourtAwardRange.Awards.admits]; omega

variable (c : BookPayments.Contract) (h : Horizon) (start : Moment) (b : PaymentAllocation.Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)
  (key : PaymentAllocation.Side → Discharge.Target K P) (episode : K)
  (different : BookPayments.distinct key) (d : Interest K P) (r : Profile) (t : Terms K P)


local notation "Q" => context c h start b rs key episode d r t
local notation "L" => jointModel c h start b xs rs key episode d r
local notation "A" => BookReadings.assess (date h) r
local notation "M" => integrated c h start b xs rs key episode d r t

theorem outcomes (v : valid Q) {x} (left : Witness L A x) :
    ∃ bounds, domain Q = .ok bounds ∧ ∀ n, bounds.admits n ↔
      ∃ y, (Witness M A (x,y) ∧ y.choice = n) ∧
        ∀ z, (Witness M A (x,z) ∧ z.choice = n) → z = y := by
  obtain ⟨bounds,read,exactly⟩ := domain_exact Q v
  refine ⟨bounds,read,?_⟩
  intro n
  rw [← exactly,← choices c h start b xs rs key episode d r t v left n]
  constructor
  · rintro ⟨y,w,e⟩
    refine ⟨y,⟨w,e⟩,?_⟩
    rintro z ⟨w',e'⟩
    exact unique Q ((Composition.witness_iff ..).mp w').2.1
      ((Composition.witness_iff ..).mp w).2.1 (e'.trans e.symm)
  · rintro ⟨y,p,_⟩
    exact ⟨y,p⟩

end Obligations.Audit.BookSanctions
