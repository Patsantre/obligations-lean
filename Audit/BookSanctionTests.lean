import Audit.BookSanctionExact
import Audit.BookPaymentLiabilityTests

namespace Obligations.Audit.BookSanctionTests
open Consistency Composition BookPayments BookReadings BookSanctions BookPaymentLiabilityTests

abbrev sourceFile := BookPaymentLiabilityTests.file
def doc (n : Nat) : Damages.PenaltyAward String String :=
  ⟨sourceFile.ref,"рубль",.offset,⟨40,40,n⟩,⟨2,0⟩,⟨4,0⟩⟩

def policy : BookSanctions.Terms String String :=
  let u := CourtAwardHistory.Examples.terms
  ⟨⟨sourceFile.ref,u.currency,u.clause,u.agreed,u.statutory,u.statuteApplies,u.mayIncrease,
    u.fixedClause⟩,⟨2,0⟩,CourtAwardHistory.Examples.hearing.assessment.history,some (doc 16),
    ⟨sourceFile.ref,.agreement "условие о совместном взыскании",.together,.decided true ⟨1,0⟩⟩,[]⟩

abbrev ctx := context c h start b rs key "просрочка" d sarbash
abbrev pending := {policy with record := none}

theorem checked : valid (ctx policy) :=
  ⟨admissible.2.2,rfl,rfl,.inr ⟨16,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem before : valid (ctx pending) :=
  ⟨admissible.2.2,rfl,rfl,.inl rfl,rfl,rfl,rfl,rfl,rfl⟩

example (n : Nat) : allowed (ctx pending) (some n) ↔ 12 ≤ n ∧ n ≤ 39 :=
  unfiled _ before rfl _

example (n : Option Nat) : allowed (ctx policy) n ↔ n = some 16 :=
  filed _ checked (doc := doc 16) rfl rfl n

abbrev full := integrated c h start b xs rs key "просрочка" d sarbash policy

theorem all_results : ∃ out, Witness full BookPaymentLiabilityTests.atDate out ∧
    out.1.2.interest = .ok 4 ∧ out.1.2.damages = .ok 16 ∧
    out.2.offsetOnly = some (16,4) ∧ out.2.combined = some ⟨4,16,0⟩ := by
  obtain ⟨x,l,_,_,i,loss⟩ := result
  obtain ⟨y,w,e⟩ := (extend _ checked (some 16)).mpr
    ((filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl)
  have laws := ((BookSanctions.witness_iff ..).mp w).2
  have p := laws .offset
  have f := laws .combined
  simp only [law,e] at p f
  obtain ⟨pair,eq,pw⟩ := p
  refine ⟨(x,y),combine c h start b xs rs key "просрочка" d sarbash policy l w,i,loss,?_,f.1⟩
  change y.offsetOnly = _
  rw [eq,pw.1.1]
  rfl

def tiny : BookSanctions.Terms String String :=
  let f := policy.fixed
  {pending with
    fixed := ⟨f.ref,f.currency,{f.clause with tariff := PenaltyConsistency.fixed 1},1,0,false,false,rfl⟩
    court := {policy.court with accrued := ⟨.contract,1⟩,floor := 0}}

abbrev alternate := {ctx tiny with reading := {sarbash with keepMinimum := true}}

theorem tiny_ok : valid (ctx tiny) :=
  ⟨admissible.2.2,rfl,rfl,.inl rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem alternate_ok : valid alternate :=
  ⟨admissible.2.2,rfl,rfl,.inl rfl,rfl,rfl,rfl,rfl,rfl⟩

example : allowed (ctx tiny) none ∧ ¬ allowed (ctx tiny) (some 1) ∧
    allowed alternate (some 1) ∧ ¬ allowed alternate none :=
  ⟨(unfiled _ tiny_ok rfl _).mpr trivial,(unfiled _ tiny_ok rfl _).mp,
    (unfiled _ alternate_ok rfl _).mpr ⟨by decide,by decide⟩,(unfiled _ alternate_ok rfl _).mp⟩

def receipt : Damages.Receipt String String :=
  ⟨sourceFile.ref,"платёж","рубль",⟨3,0⟩,⟨3,0⟩,.paidPenalty,18⟩
abbrev paid := context c h start b rs key "просрочка"
  {d with file := {sourceFile with receipts := [receipt]}} sarbash {policy with payments := [receipt]}

theorem paid_ok : valid paid :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,.inr ⟨16,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

example : CourtInterestSettlement.jointBalances (hearing paid) (BookSanctions.file paid) 16
    (BookSanctions.account paid) {} paid.terms.relation = .ok ⟨2,0,0⟩ := recompute _ paid_ok 16

example : ¬ valid (ctx {policy with relation :=
    {policy.relation with applies := .decided true ⟨5,0⟩}}) := by
  intro bad
  have wrong : none = some true := bad.2.2.2.2.2.2.1
  contradiction

example : domain (ctx pending) = .ok (.interval 12 39) ∧
    domain (ctx policy) = .ok (.interval 16 16) ∧
    domain (ctx tiny) = .ok .openMinimum ∧ domain alternate = .ok (.interval 1 1) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookSanctionTests
