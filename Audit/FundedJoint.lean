import Audit.FundedApplications

namespace Obligations.Audit.FundedJoint
open ClaimTransfer Bargain Consistency RecipientPayment ThirdPartyPayment PaymentAllocation
open FundedSeries FundedViews ThirdPartyCalendar NoticeCalendar NoticeScenarios NoticeCopies
open FundedApplications
open Surety (Moment)
variable {D K P I Q R J : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (cuts : J → Moment)
variable (a : Assessment (Input K P) Unit)

def Supports (v : K → Nat) :=
  let b := book h r
  ∀ j z, TurnoverCalendar.ledger b a.history (cuts j) = .ok z →
    SharedReceipts.respects (ReceiptCalendar.classify b ev) v (PairTurnover.slice b.series.base z).atOld

def low (id : K) := (ReceiptCalendar.classify (book h r) ev id).getD 0

theorem supported (ok : domain h r ev cuts a) :
    Supports h r ev cuts a (low h r ev) := by
  let b := book h r
  intro j z run
  obtain ⟨_,_,other,out,e,computed⟩ := ok.2.2.2.2.2 j
  cases Except.ok.inj (e.symm.trans run)
  have valid := PairTurnover.valid (A := Unit) b.series.base _ ev r.through (cuts j) out computed
  constructor
  · intro row m
    obtain ⟨id,lot⟩ := row
    have cap : ∀ n, ReceiptCalendar.classify b ev id = some n → n ≤ lot.possibleAssigned :=
      (valid id lot m).2
    change (ReceiptCalendar.classify b ev id).getD 0 ≤ lot.possibleAssigned
    cases e : ReceiptCalendar.classify b ev id with
    | none => exact Nat.zero_le _
    | some n => exact cap n e
  · intro row _ n eq
    unfold low
    rw [eq]; rfl

theorem view (ok : domain h r ev cuts a) (v : K → Nat) (all : Supports h r ev cuts a v)
    (o : ThirdPartyClaims.Outcome P I) (w : Snapshot h r.through o)
    (z : State h r) (first : Origin h r o z) (j : J) :
    ∃ u, linked h r ev cuts a.history o z v j u := by
  let b := book h r
  let ns := current b a.history (cuts j)
  let c := chain h r ns
  obtain ⟨begins,valid,last,out,run,computed⟩ := ok.2.2.2.2.2 j
  obtain ⟨notice,cert⟩ := NoticeJudgment.jointly_realizable _ valid
  have respect := all j last run
  obtain ⟨moves,rows,m,p,eq⟩ := SeriesOpening.replay c (cuts j)
    ((SeriesOpening.unchanged b.series ns _).mpr begins) z (first.2.2.2.2.2.2 ns)
  exact ⟨⟨notice,last,out⟩,cert,run,computed,respect,SharedReceipts.local_balance _ _ v _ respect,
    last.account.balanced.trans (figures h r o ok.2.2.1 w).2.2.symm,
    moves,rows,m,p,eq.symm.trans run⟩

theorem witness (ok : domain h r ev cuts a) (o : Result h r J) (fit : possible h r ev cuts a o) :
    Composition.Witness (model h r ev cuts) a o := by
  refine (ParagraphSources.Applications.dated_iff ..).mpr ⟨fit,?_⟩
  obtain ⟨xs,cut,known,unit⟩ := a
  obtain ⟨e,f,good,_,_,all⟩ := ok
  dsimp only at e f
  subst cut known
  cases unit
  obtain ⟨w,_,views⟩ := fit
  intro i active
  cases i with
  | source i => exact ((Family.witness_iff ..).mp w).2 i active
  | share i => exact (opening h r o.payment good w).2
  | letter j v => exact instruction _ _ v active (all j).2.1 (views j).1
  | defence j v =>
    exact timing (atDate (book h r) xs (cuts j)) (o.views j).notice v active (views j).1
  | account j z =>
    have eq : z = (o.views j).state := Except.ok.inj (Eq.trans (Eq.symm active) (views j).2.1)
    subst z
    exact ((PairTurnover.exact (A := SaleAct I) (book h r).series.base _ ev r.through
      (cuts j) _).mp (views j).2.2.1).2

theorem assignments (ok : domain h r ev cuts a) (v : K → Nat) :
    (∃ o, Composition.Witness (model h r ev cuts) a o ∧ o.assigned = v) ↔
      Supports h r ev cuts a v := by
  constructor
  · rintro ⟨o,w,rfl⟩
    obtain ⟨⟨_,_,all⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
    intro j z run
    have e : z = (o.views j).state := Except.ok.inj (run.symm.trans (all j).2.1)
    subst z
    exact (all j).2.2.2.1
  · intro valid
    obtain ⟨o,w⟩ := snapshot h r ok.2.2.1
    obtain ⟨z,init⟩ := origin h r o ok.2.2.1 w
    have each := view h r ev cuts a ok v valid o w z init
    let result : Result h r J := ⟨o,z,fun j => (each j).choose,v⟩
    exact ⟨result,witness h r ev cuts a ok result ⟨w,init,fun j => (each j).choose_spec⟩,rfl⟩

theorem realizable : JointlyRealizable (model h r ev cuts) := by
  intro input valid
  obtain ⟨o,w,_⟩ := (assignments h r ev cuts input valid.1 _).mpr
    (supported h r ev cuts input valid.1)
  exact ⟨o,w⟩

/-- При одной истории писем идентичны срезы и начальный счёт даже при
различных допустимых квалификациях невыясненных поступлений. -/
theorem unique_views (valid : (model h r ev cuts).admissible a)
    (x y : Result h r J) (left : Composition.Witness (model h r ev cuts) a x)
    (right : Composition.Witness (model h r ev cuts) a y) :
    x.initial = y.initial ∧ x.views = y.views ∧
    x.payment.money.third.acquiredPrincipal = y.payment.money.third.acquiredPrincipal ∧
    x.payment.money.third.sellerPrincipal = y.payment.money.third.sellerPrincipal := by
  obtain ⟨⟨wx,ix,allX⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp left
  obtain ⟨⟨wy,iy,allY⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp right
  have good := valid.1.2.2.1
  obtain ⟨px,sx,_⟩ := figures h r _ good wx
  obtain ⟨py,sy,_⟩ := figures h r _ good wy
  have first := Except.ok.inj ((ix.2.2.2.2.2.2 a.history).symm.trans (iy.2.2.2.2.2.2 a.history))
  refine ⟨first,funext fun j => ?_,px.trans py.symm,sx.trans sy.symm⟩
  have adm := (valid.1.2.2.2.2.2 j).2.1
  have notice := Except.ok.inj ((deterministic _ _ adm (allX j).1).symm.trans
    (deterministic _ _ adm (allY j).1))
  have state := Except.ok.inj ((allX j).2.1.symm.trans (allY j).2.1)
  have computed := (allX j).2.2.1
  rw [state] at computed
  have sums := Except.ok.inj (computed.symm.trans (allY j).2.2.1)
  generalize x.views j = l at notice state sums ⊢
  generalize y.views j = m at notice state sums ⊢
  cases l; cases m
  rw [View.mk.injEq]
  exact ⟨notice,state,sums⟩

end Obligations.Audit.FundedJoint
