import Audit.BookClaimDefence
import Audit.BookImputeBridge
namespace Obligations.Audit.BookClaimDivision
open PaymentAllocation Consistency Composition PaymentDischargeConsistency
open BookPointLinks (Receipt)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Row where
  money : Receipt
  facts : BookImpute.Pair

structure Line where
  share : Amounts
  spare : Nat
  deriving DecidableEq

inductive Problem where
  | priority (reason : BookImpute.Gap)
  | amount (reason : Unresolved)
  deriving DecidableEq

def after (b : Amounts) (x : Line) : Amounts :=
  ⟨b.first - x.share.first,b.second - x.share.second⟩

variable (b : Amounts) (r : Row) (x : Line)
def step : Except Problem Line :=
  match BookImpute.choose r.facts with
  | .error why => .error (.priority why)
  | .ok k => match k.credit b r.money.amount with
    | .error why => .error (.amount why)
    | .ok d => .ok ⟨d.shares,d.unapplied⟩

def lawful :=
  ∃ k, BookImpute.choose r.facts = .ok k ∧
    k.Allows b (min r.money.amount (room k b)) x.share ∧
    x.share.total + x.spare = r.money.amount

def accounts : Account → Nat
  | .debt .first => (after b x).first
  | .debt .second => (after b x).second
  | .unapplied => x.spare

def request (k : Order) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨b,r.money.amount,k⟩,r.money.whenPaid,r.money.whenPaid,()⟩

def closed (due got : Nat) (h : got ≤ due) :=
  Money.remainingClaim (Obligation.mk r.money.payer r.money.recipient (.perform due))
    id ⟨due,got⟩ rfl (.credited h) = none

def registered :=
  ∃ k, BookImpute.choose r.facts = .ok k ∧
    combined.admissible (request b r k) ∧
    Witness combined (request b r k) (x.share,accounts b x) ∧
    ∃ h : x.share.first ≤ b.first, ∃ g : x.share.second ≤ b.second,
      (closed r b.first x.share.first h ↔ x.share.first = b.first) ∧
      (closed r b.second x.share.second g ↔ x.share.second = b.second)

theorem posting (k : Order) (order : BookImpute.choose r.facts = .ok k)
    (d : Distribution b r.money.amount) (run : k.credit b r.money.amount = .ok d) :
    lawful b r ⟨d.shares,d.unapplied⟩ ∧ registered b r ⟨d.shares,d.unapplied⟩ := by
  have clk : r.money.whenPaid.before r.money.whenPaid = false := by simp [Surety.Moment.before]
  have ready := PaymentDirectionConsistency.admissible_of_credit (request b r k) clk d run
  have real := posted_witness (request b r k) ready d run
  refine ⟨⟨k,order,real.1.1,d.accountedFor⟩,k,order,(combined_admissible _).mpr ready,?_,
    d.withinFirst,d.withinSecond,?_,?_⟩
  · have eq : accounts b ⟨d.shares,d.unapplied⟩ = executed (request b r k).history d := by
      funext i
      cases i with
      | unapplied => rfl
      | debt s => cases s <;> rfl
    rw [eq]
    exact real
  · exact remainingClaim_after_credit r.money.payer r.money.recipient id b r.money.amount d .first
  exact remainingClaim_after_credit r.money.payer r.money.recipient id b r.money.amount d .second

theorem read (h : step b r = .ok x) : lawful b r x ∧ registered b r x := by
  unfold step at h
  cases e : BookImpute.choose r.facts with
  | error => rw [e] at h; contradiction
  | ok k =>
    rw [e] at h
    cases c : k.credit b r.money.amount with
    | error => simp [c] at h
    | ok d =>
      simp only [c,Except.ok.injEq] at h
      subst x
      exact posting b r k e d c

theorem exact : step b r = .ok x ↔ lawful b r x := by
  constructor
  · exact fun h => (read b r x h).1
  rintro ⟨k,e,a,s⟩
  obtain ⟨d,run,_,ok⟩ := credit_exists k b r.money.amount
    (PaymentDirectionConsistency.feasible_of_allows a)
  have eq := k.shares_unique _ _ _ _ a ok
  have bal := d.accountedFor
  rw [eq] at s
  have extra : x.spare = d.unapplied := by omega
  rw [step,e]
  simp only [run,Except.ok.injEq]
  cases x
  simp_all only [Line.mk.injEq]

theorem law_balance (h : lawful b r x) :
    (after b x).first + x.share.first = b.first ∧
    (after b x).second + x.share.second = b.second ∧
    x.share.first + x.share.second + x.spare = r.money.amount := by
  obtain ⟨_,_,⟨a,c,_⟩,bal⟩ := h
  exact ⟨Nat.sub_add_cancel a,Nat.sub_add_cancel c,bal⟩

def reasoning :=
  (∀ s form t, r.facts.notice = .sent form s (some true) t →
    (t = .before ∨ t = .during ∨ t = .prompt) →
    Order.Allows (.only s) b (min r.money.amount (room (.only s) b)) x.share) ∧
  (BookImpute.intent r.facts.notice = .ok none → r.facts.special = .usual →
    r.facts.secured .first = some false → r.facts.secured .second = some true →
    x.share.first = min r.money.amount b.first) ∧
  (BookImpute.choose r.facts = .ok .proportional →
    let used := min r.money.amount b.total
    BookImpute.fits b.total used [b.first,b.second] ∧
    [x.share.first,x.share.second] = BookImpute.divide b.total used [b.first,b.second])

theorem reasons (h : lawful b r x) : reasoning b r x := by
  obtain ⟨k,e,a,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro s form t notice timely
    have choice := BookImpute.priority r.facts s form t timely
    rw [←notice] at choice
    have same : k = .only s := Except.ok.inj (e.symm.trans choice)
    subst k
    exact a
  · intro no usual free secured
    have eq := BookImpute.unsecured r.facts no usual free secured
    have same : k = .firstThen .first := Except.ok.inj (e.symm.trans eq)
    subst k
    have first : x.share.first = min (min r.money.amount b.total) b.first := a.2.2.2
    simp only [Amounts.total] at first
    omega
  intro choice
  have same : k = .proportional := Except.ok.inj (e.symm.trans choice)
  subst k
  have shares := (BookImpute.tied b x.share r.money.amount).mpr a
  have prop := ((BookImpute.run ..).mp shares).1
  exact (BookImpute.exact_shares _ _ b.total (min r.money.amount b.total) (Nat.min_le_right ..)
    (by simp [BookImpute.total,Amounts.total] : BookImpute.total [b.first,b.second] ≤ b.total)).mp prop

end Obligations.Audit.BookClaimDivision
