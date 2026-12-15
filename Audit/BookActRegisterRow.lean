import Audit.BookCostRegisterComplete
import Audit.BookActRegisterSpec
namespace Obligations.Audit.BookActRegister
open BookFill BookFill.ChargeTests BookChoiceGroups Consistency Composition BookReadings
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def noticeRow (x : bundle.values) : Answer :=
  let y : UnilateralConsistency.Outcome := x (.inl (.inr .notice))
  (y.effective,y.incurred)

def cut := returned.order.asOf

theorem actual (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) :
    noticeRow x = (false,some 0) := by
  have sol : Block.solved T sarbash (exchangeBlock String) (exchangeSource returned)
      (fun i => x (.inl (.inr i))) := fun i => h (.inl (.inr i))
  obtain ⟨_,_,_,off,zero⟩ := restored_later _ sol
  exact Prod.ext off zero

abbrev Horizon := Option Nat
def untilDay (l : Horizon) (d : Nat) : Nat := l.elim d (min d)
def trim (l : Horizon) (p : Plan) : Plan :=
  match l,p with
  | some t,some (d,n) => if d ≤ t then some (d,n) else none
  | _,_ => p

theorem trimmed (l : Horizon) (p : Plan) (d : Nat) :
    atDay (trim l p) d = atDay p (untilDay l d) := by
  rcases l with _|t <;> rcases p with _|⟨a,n⟩ <;> try rfl
  by_cases h : a ≤ t <;> by_cases b : a ≤ d <;>
    simp [trim,h,b,atDay,untilDay,Option.elim,Nat.le_min]

def fits (v : Version) := ready v && decide (atDay (plan v) cut = (false,some 0))
def result (l : Horizon) (v : Version) := trim l (plan v)

abbrev Report := Nat → Nat → Bool × Option BookTerms.Balance
def publish (p : Plan) : Report := fun d paid =>
  ((atDay p d).1,BookTerms.settle (atDay p d).2 paid)

theorem publishExact (p q : Plan) : publish p = publish q ↔ p = q := by
  refine ⟨fun h => (identify _ _).mp ?_,by rintro rfl; rfl⟩
  intro d
  exact (paidExact _ _ 0).mp (congrFun (congrFun h d) 0)

def report (l : Horizon) (v : Version) (x : bundle.values) (r : Report) :=
  ∃ y : Nat → Answer, (∀ d, complies v d (y d)) ∧ y cut = noticeRow x ∧
    ∀ d paid, r d paid = ((y (untilDay l d)).1,BookTerms.settle (y (untilDay l d)).2 paid)

theorem reportExact (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) (l : Horizon) (v : Version) (r : Report) :
    report l v x r ↔ fits v = true ∧ r = publish (result l v) := by
  simp only [report,compliesExact,actual ns x h,fits,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,ok,e,each⟩
    refine ⟨⟨(ok cut).1,(ok cut).2.symm.trans e⟩,?_⟩
    funext d paid
    rw [each,(ok _).2]
    simp only [publish,result,trimmed]
  rintro ⟨⟨good,off⟩,rfl⟩
  refine ⟨atDay (plan v),fun _ => ⟨good,rfl⟩,off,?_⟩
  intro d paid
  simp only [publish,result,trimmed]

end Obligations.Audit.BookActRegister
