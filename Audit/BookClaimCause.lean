import Audit.BookClaimSecurity
import Audit.BookExpenseLinkCosts
namespace Obligations.Audit.BookClaimCause
open IndependentGuarantee BeneficiaryLiability
open BookClaimSecurity BookBeneficiary BookShareHistory
open BookUnified (ledger105)
open BookFilingFamily (Core)
open BookSameData (Expenses)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

inductive Reading where | recorded | noCallIfPaid
  deriving DecidableEq

def anyway : Reading → Bool → Nat
  | .noCallIfPaid,true => 0
  | _,_ => 400

def loss (r : Reading) (closed : Bool) := ledger105.contract.paid - anyway r closed

def divide (f : Schedule) (r : Reading) (closed : Bool) :=
  assigned (loss r closed) (f (loss r closed) 420)

def evaluate (n : Nat) (s : Option Shares) (x : Nat) :=
  let ev := {BookExpenseLink.evidence s x (.attributable .unjustifiedDemand) with
    findings := [⟨⟨16,1⟩,[.unjustifiedDemand],some n⟩]}
  (assess (BookBank.file ledger105 true) BookExpenseLink.recourse ev BookBankGap.actual.cut).map
    fun a => (a.paymentLoss,a.bankCapitalCeiling,a.bankBalance,a.principalBalance)

theorem zero (x : Nat) :
    evaluate 0 none x = .ok (⟨30,420,0⟩,some 30,30,420+x) := by rfl

theorem only (s : Shares) :
    allocate ⟨30,420,0⟩ 450 (some s) = .ok s ↔ s = ⟨30,420,0⟩ := by
  rw [GuaranteeLossConsistency.allocation_proved]
  cases s
  simp [GuaranteeLossConsistency.feasible,Shares.total]
  omega

theorem full (f : Schedule) (h : legal 450 f) (n : Nat) (hn : n ≤ 450) :
    f 450 n = n := by
  have a := limits 450 f h 450 n (by decide) hn
  omega

theorem settled (f : Schedule) (h : legal 450 f) (r : Reading) (closed : Bool) (x : Nat) :
    let s := divide f r closed
    evaluate (anyway r closed) (some s) x = .ok (s,some 30,s.bank,s.principal+x) ∧
    s.bank + (s.principal+x) = loss r closed + x ∧ s.bank ≤ BookBank.borne ledger105 := by
  have a := limits 450 f h 50 420 (by decide) (by decide)
  have ok := (h.2 50 (by decide)).2.2 420 (by decide)
  have ordinary : let s := assigned 50 (f 50 420)
                  evaluate 400 (some s) x = .ok (s,some 30,s.bank,s.principal+x) ∧
                  s.bank + (s.principal+x) = 50 + x ∧ s.bank ≤ 30 := by
    refine ⟨BookExpenseLink.attached _ ok x,?_⟩
    simp only [assigned]
    omega
  cases r <;> cases closed
  · exact ordinary
  · exact ordinary
  · exact ordinary
  change let s := assigned 450 (f 450 420)
         evaluate 0 (some s) x = .ok (s,some 30,s.bank,s.principal+x) ∧
         s.bank + (s.principal+x) = 450 + x ∧ s.bank ≤ 30
  rw [full f h 420 (by decide)]
  exact ⟨rfl,by change 30+(420+x)=450+x; omega,Nat.le_refl _⟩

theorem reuse (f : Schedule) (h : legal 450 f) (r : Reading) (closed : Bool) :
    allocate ⟨30,420,0⟩ (loss r closed) (some (divide f .recorded closed)) =
      .ok (divide f .recorded closed) ↔ r = .recorded ∨ closed = false := by
  have ok := (h.2 50 (by decide)).2.2 420 (by decide)
  cases r <;> cases closed
  · exact iff_of_true ok (.inl rfl)
  · exact iff_of_true ok (.inl rfl)
  · exact iff_of_true ok (.inr rfl)
  change allocate _ 450 (some (assigned 50 (f 50 420))) = .ok (assigned 50 (f 50 420)) ↔ _
  rw [only]
  simp [assigned]
  omega

variable (e : Expenses) (xs : List Row) (zs : List Point) (core : Core)

theorem state (u : BookClaimSeries.uniform e xs zs core) :
    legal 450 core.schedule ∧ records (xs ++ entries zs) core.schedule ∧
    BookBeneficiary.check (anchors 450 50 zs) = true := by
  have a := (u.1 .common).1.2.2 _ (BookFilingIdentity.totalChoice 0)
    (BookFilingIdentity.orderChoice .common 0)
  obtain ⟨h,w,⟨_,_,f,hf,_⟩,_⟩ := a.2.2.2.1
  exact ⟨h,w,(BookBeneficiary.check_iff _).mpr ((curve_iff _).mp ⟨f,hf.1,hf.2.1⟩)⟩

theorem conflict (f : Schedule) (h : legal 450 f) (n v : Nat) (hn : n ≤ 450) :
    (consistent 450 450 [⟨n,v⟩] (f 450)) ↔ v = n := by
  have ok := h.2 450 (by decide)
  constructor
  · intro a
    exact (a.2.1 ⟨n,v⟩ (by simp [anchors])).symm.trans (full f h n hn)
  intro eq
  subst v
  refine ⟨ok.1,?_,ok.2.2⟩
  intro p m
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ok.2.1 _ (by simp [anchors])
  · exact ok.2.1 _ (by simp [anchors])
  exact full f h n hn

end Obligations.Audit.BookClaimCause
