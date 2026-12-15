import Audit.BookClaimCases
namespace Obligations.Audit.BookClaimDefence
open BookClaimOpening BookClaimReview
open Consistency Composition Paragraphs SeveralDebtors PersonalDefenceConsistency
open Surety (Moment)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Defence where
  prior : ClaimFacts
  affected : String
  event : PersonalEvent

abbrev Request := Claim String Nat
abbrev Result := Request → Prop
def first := instanceAt ⟨.notion,0⟩ ⟨String,Nat,inferInstance,PUnit.unit⟩
def third := instanceAt ⟨.notion,2⟩ ⟨String,Nat,inferInstance,PUnit.unit⟩

variable (cut seen : Moment) (o : Source) (d : Defence)
def facts (p : String) : ClaimFacts :=
  {d.prior with valid := p = o.target.debtor ∧ Formation.established o cut seen ∧ d.prior.valid}

def input : Assessment (History String Nat) Unit :=
  ⟨⟨o.target.creditor,fun _ => .perform o.principal,facts cut seen o d,d.affected,d.event⟩,cut,seen,()⟩

def passes :=
  (if o.target.debtor = d.affected then d.event.apply d.prior else d.prior).PassesTwoChecks

def answers (q : Request) :=
  q.claimant = o.target.creditor ∧ q.respondent = o.target.debtor ∧
  q.requested = .perform o.principal ∧ Formation.established o cut seen ∧ passes o d

theorem apply_exact (p : String) :
    (record (facts cut seen o d) d.affected d.event p).PassesTwoChecks ↔
      p = o.target.debtor ∧ Formation.established o cut seen ∧ passes o d := by
  by_cases h : p = o.target.debtor
  · subst p
    unfold record passes
    split <;> cases d.event <;>
      simp [facts,PersonalEvent.apply,ClaimFacts.PassesTwoChecks,and_assoc]
  unfold record
  split <;> cases d.event <;>
    simp [facts,h,PersonalEvent.apply,ClaimFacts.PassesTwoChecks]

theorem result_exact (out : Result) (w : Witness (model String Nat) (input cut seen o d) out) :
    out = answers cut seen o d := by
  funext q
  apply propext
  refine (w.1 q).trans ?_
  change (q.claimant = o.target.creditor ∧ q.respondent = q.respondent ∧
    q.requested = .perform o.principal) ∧
    (record (facts cut seen o d) d.affected d.event q.respondent).PassesTwoChecks ↔ _
  rw [apply_exact]
  simp [answers,and_assoc,and_left_comm,and_comm]

def both (out : Result) :=
  Witness first.model (input cut seen o d) out ∧ Witness third.model (input cut seen o d) out

theorem registered (time : seen.before cut = false) :
    both cut seen o d (answers cut seen o d) := by
  obtain ⟨y,h⟩ := personalDefence_realizable String Nat (input cut seen o d) time
  rw [←result_exact _ _ _ _ y h]
  exact ⟨h,h⟩

variable (b : Bundle) (events : Key → Defence)
def connected :=
  ∃ answer : Key → Result, ∀ x ∈ b.files,
    let a := source x
    let k := a.target
    let r := answer k
    both start b.seen a (events k) r ∧
    ∀ q, r q ↔ q.claimant = k.creditor ∧ q.respondent = k.debtor ∧
      q.requested = .perform a.principal ∧ passes a (events k)

theorem extend (h : initial b) : connected b events := by
  refine ⟨fun k q => ∃ x ∈ b.files, (source x).target = k ∧
    answers start b.seen (source x) (events k) q,?_⟩
  intro x i
  have same : (fun q => ∃ y ∈ b.files, (source y).target = (source x).target ∧
      answers start b.seen (source y) (events (source x).target) q) =
      answers start b.seen (source x) (events (source x).target) := by
    funext q
    apply propext
    constructor
    · rintro ⟨y,j,k,v⟩
      rw [h.2.2.2.1 x i y j k] at v
      exact v
    exact fun v => ⟨x,i,rfl,v⟩
  have established := (claims start b.seen x ((accepted_iff ..).mpr (h.2.2.1 x i))).1
  dsimp only
  rw [same]
  refine ⟨registered _ _ _ _ established.2.2.2.1,?_⟩
  intro q
  refine (iff_of_eq (congrFun same q)).trans ?_
  simp only [answers,established,true_and]

def integrated (v : Bool) (e : BookSameData.Expenses) (xs : List BookShareHistory.Row)
    (zs : List BookBeneficiary.Point) :=
  BookClaimBank.joint b v e xs zs ∧ ∀ f, connected b f

theorem all105 (v : Bool) (e : BookSameData.Expenses) (xs : List BookShareHistory.Row)
    (zs : List BookBeneficiary.Point) :
    integrated b v e xs zs ↔ BookAcrossPayments.background e xs zs ∧ check b v = true := by
  rw [←BookClaimBank.joint105]
  exact ⟨And.left,fun h => ⟨h,fun f => extend b f h.choose_spec.2.1⟩⟩

theorem witness105 :
    ∀ v, integrated BookClaimCases.base v BookSameData.bill [] BookEditionsTests.points := by
  intro v
  apply (all105 ..).mpr
  refine ⟨BookAcrossPayments.bg,?_⟩
  cases v <;> rfl

theorem outsider (q : Request) (ne : q.respondent ≠ o.target.debtor)
    (out : Result) (ok : both cut seen o d out) : ¬ out q := by
  rw [result_exact cut seen o d out ok.1]
  exact fun h => ne h.2.1

def plea (person : String) : Defence :=
  ⟨⟨True,True,False⟩,person,.limitationPleaded⟩

theorem defence_matters (p : String) (ne : p ≠ o.target.debtor)
    (h : Formation.established o cut seen) :
    let ask : Request := ⟨o.target.creditor,o.target.debtor,.perform o.principal⟩
    answers cut seen o (plea p) ask ∧
    ¬ answers cut seen o (plea o.target.debtor) ask := by
  simp [answers,passes,plea,Ne.symm ne,PersonalEvent.apply,ClaimFacts.PassesTwoChecks,h]

end Obligations.Audit.BookClaimDefence
