import Audit.BookClaimCausation
namespace Obligations.Audit.BookClaimRevisedCosts
open IndependentGuarantee BeneficiaryLiability BookAnnex
open BookClaimCausation (distribution)
open BookShareHistory (legal Schedule)
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def finding (g : Ground) (n : Nat) : Finding := ⟨⟨16,1⟩,grounds g,some n⟩

def assessAt (n : Nat) (g : Ground) (s : Shares) (x y : Nat) (a b : Cause) :=
  (assess BookAnnex.file BookExpenseLink.recourse
    {dossier (grounds g) (some s) x y (reason a) (reason b) with
      findings := [finding g n]} BookBankGap.actual.cut).map
    fun z => (z.paymentLoss,z.bankCapitalCeiling,z.bankBalance,z.principalBalance)

theorem read (g : Ground) (n : Nat) :
    BookFinding.actual [finding g n] BookBankGap.actual.cut = .ok (finding g n) := by
  rw [BookFinding.fold]
  change BookFinding.finish [finding g n] (some (finding g n)) = _
  have ok := (BookFinding.same_iff (finding g n) (finding g n)).mpr (BookFinding.reflexive _)
  simp [BookFinding.finish,BookFinding.conflict,ok]

variable (f : Schedule) (n : Nat)
theorem allocated (hf : legal 450 f) :
    allocate ⟨30,420,0⟩ (min 450 (450-n)) (some (distribution f n)) =
      .ok (distribution f n) := by
  rw [Nat.min_eq_right (by omega)]
  exact (hf.2 (450-n) (by omega)).2.2 420 (by decide)

theorem both (hf : legal 450 f) (x y : Nat) (a b : Cause) :
    assessAt n .both (distribution f n) x y a b = result .both (distribution f n) x y a b := by
  conv =>
    lhs
    unfold assessAt
    arg 2
    whnf
    pattern beneficiaryFindingAt% _ _
    change BookFinding.actual [finding .both n] BookBankGap.actual.cut
    rw [read]
  conv =>
    lhs
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ (min 450 (450-n)) (some (distribution f n))
    rw [allocated f n hf]
  cases a <;> cases b <;> first | rfl | (cases x <;> first | rfl | (cases y <;> rfl))

theorem demand (hf : legal 450 f) (x y : Nat) (a b : Cause) :
    assessAt n .demand (distribution f n) x y a b = result .demand (distribution f n) x y a b := by
  conv =>
    lhs
    unfold assessAt
    arg 2
    whnf
    pattern beneficiaryFindingAt% _ _
    change BookFinding.actual [finding .demand n] BookBankGap.actual.cut
    rw [read]
  conv =>
    lhs
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ (min 450 (450-n)) (some (distribution f n))
    rw [allocated f n hf]
  cases a <;> cases b <;> first | rfl | (cases x <;> first | rfl | (cases y <;> rfl))

theorem document (hf : legal 450 f) (x y : Nat) (a b : Cause) :
    assessAt n .document (distribution f n) x y a b = result .document (distribution f n) x y a b := by
  conv =>
    lhs
    unfold assessAt
    arg 2
    whnf
    pattern beneficiaryFindingAt% _ _
    change BookFinding.actual [finding .document n] BookBankGap.actual.cut
    rw [read]
  conv =>
    lhs
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ (min 450 (450-n)) (some (distribution f n))
    rw [allocated f n hf]
  cases a <;> cases b <;> first | rfl | (cases x <;> first | rfl | (cases y <;> rfl))

theorem allGrounds (hf : legal 450 f) (g : Ground) (x y : Nat) (a b : Cause) :
    assessAt n g (distribution f n) x y a b = result g (distribution f n) x y a b := by
  cases g
  · exact demand _ _ hf _ _ _ _
  · exact document _ _ hf _ _ _ _
  · exact both _ _ hf _ _ _ _

def accepted (e : BookSameData.Expenses) (u v : Nat) :=
  let s := distribution f n
  assessAt n e.g s e.x e.y e.a e.b = .ok (s,some 30,u,v)

theorem costs (hf : legal 450 f) (e : BookSameData.Expenses) (u v : Nat) :
    accepted f n e u v ↔ ∃ i j, cost e.g e.x e.a = some i ∧ cost e.g e.y e.b = some j ∧
      u = (distribution f n).bank+i ∧ v = (distribution f n).principal+j := by
  simp only [accepted,allGrounds f n hf,result]
  cases _a : cost e.g e.x e.a <;> cases _b : cost e.g e.y e.b <;> simp [eq_comm]

end Obligations.Audit.BookClaimRevisedCosts
