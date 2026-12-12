import Audit.ChoiceDirectionBalance
import Audit.ClaimTransferConsistency

namespace Obligations.Audit.ChoiceBalanceTransfer
open Consistency ChoiceOfferFamily ChoiceOfferCredit ChoiceDirectionBalance PaymentDirectionConsistency ClaimTransfer

structure Deal (K Party : Type) where
  claimId : K
  dealId : K
  buyer : Party
  amount : Nat
  character : Character
  effective : Surety.Moment

def atTransfer (a : Assessment (File Party Act) Unit) (d : Deal K Party) (balance : Nat) :
    Assessment (ClaimTransferConsistency.History K Party Unit) Unit :=
  ⟨⟨⟨d.claimId,a.history.original.debtor,a.history.original.creditor,(),balance,true,d.character⟩,
    d.dealId,d.buyer,d.effective,d.amount,[]⟩,d.effective,a.knownThrough,()⟩

def ready (a : Assessment (File Party Act) Unit) (d : Deal K Party) :=
  a.cut.before d.effective = true ∧ a.knownThrough.before d.effective = false ∧
  d.buyer ≠ a.history.original.creditor ∧ d.buyer ≠ a.history.original.debtor ∧
  a.history.original.creditor ≠ a.history.original.debtor ∧ 0 < d.amount

/-- None denotes that the earlier payment left no claim for this assignment. -/
def opening (old : Party) (d : Deal K Party) (n : Nat) : Option (ClaimTransferConsistency.Result Party) :=
  if n = 0 then none else some (if d.character = .ordinary then
    ⟨d.buyer,min d.amount n,n - min d.amount n,0,0⟩ else ⟨old,n,0,0,0⟩)

def casesAtTransfer (a : Assessment (File Party Act) Unit) (received : Bool) (other : Nat)
    (f : Facts) (d : Deal K Party) :=
  (balanceCases (payment a received other) f).map (fun row => row.map (opening a.history.original.creditor d))

variable [DecidableEq K] [DecidableEq Party]

theorem opening_exact (a : Assessment (File Party Act) Unit) (d : Deal K Party)
    (ok : ready a d) (n : Nat) (o : Option (ClaimTransferConsistency.Result Party)) :
    opening a.history.original.creditor d n = o ↔
      (n = 0 ∧ o = none) ∨ (0 < n ∧ ∃ x, o = some x ∧
        Composition.Witness ClaimTransferConsistency.model (atTransfer a d n) x) := by
  by_cases zero : n = 0
  · subst n; simp [opening,eq_comm]
  · have positive : 0 < n := by omega
    obtain ⟨_,_,buyer,debtor,different,amount⟩ := ok
    have adm : ClaimTransferConsistency.model.admissible (atTransfer a d n) :=
      ⟨⟨rfl,buyer,debtor,different,positive,amount⟩,by simp [atTransfer,Surety.Moment.before]⟩
    cases o with
    | none => simp [opening,zero]
    | some x =>
      simp only [opening,zero,if_false,positive,true_and,false_and,false_or,Option.some.injEq,exists_eq_left']
      rw [ClaimTransferConsistency.opening_witness _ adm rfl]
      exact eq_comm

theorem cases_exact (a : Assessment (File Party Act) Unit) (valid : domain a)
    (received : Bool) (other : Nat) (f : Facts) (d : Deal K Party) (ok : ready a d)
    (o : Option (ClaimTransferConsistency.Result Party)) :
    Except.ok o ∈ casesAtTransfer a received other f d ↔
      ∃ n, reachable a received other f n ∧
        ((n = 0 ∧ o = none) ∨ (0 < n ∧ ∃ x, o = some x ∧
          Composition.Witness ClaimTransferConsistency.model (atTransfer a d n) x)) := by
  rw [casesAtTransfer,List.mem_map]
  constructor
  · rintro ⟨row,mem,eq⟩
    cases row with
    | error err => contradiction
    | ok n => exact ⟨n,(cases_reachable a valid received other f n).mp mem,
        (opening_exact a d ok n o).mp (Except.ok.inj eq)⟩
  · rintro ⟨n,live,result⟩
    exact ⟨.ok n,(cases_reachable a valid received other f n).mpr live,
      congrArg Except.ok ((opening_exact a d ok n o).mpr result)⟩

theorem errors_exact (a : Assessment (File Party Act) Unit) (received : Bool) (other : Nat)
    (f : Facts) (d : Deal K Party) (err : PaymentAllocation.Unresolved) :
    Except.error err ∈ casesAtTransfer a received other f d ↔
      Except.error err ∈ balanceCases (payment a received other) f := by
  rw [casesAtTransfer,List.mem_map]
  constructor
  · rintro ⟨row,mem,h⟩
    cases row with
    | ok => contradiction
    | error e => cases h; exact mem
  · intro mem; exact ⟨_,mem,rfl⟩

def outstanding (r : Option (ClaimTransferConsistency.Result Party)) : Nat :=
  match r with
  | none => 0
  | some x => x.holderLeft + x.retainedLeft

theorem opening_conserves (old : Party) (d : Deal K Party) (n : Nat) :
    outstanding (opening old d n) = n := by
  by_cases zero : n = 0
  · simp [opening,zero,outstanding]
  · by_cases transferable : d.character = .ordinary <;>
      simp [opening,zero,transferable,outstanding] <;> omega

/-- A two-creditor statement fixes the balance before assignment, even when
the amount taken by the assignee alone cannot distinguish payment histories. -/
theorem reconcile (a : Assessment (File Party Act) Unit) (valid : domain a)
    (received : Bool) (other : Nat) (f : Facts) (d : Deal K Party)
    (o : Option (ClaimTransferConsistency.Result Party)) :
    Except.ok o ∈ casesAtTransfer a received other f d ↔
      reachable a received other f (outstanding o) ∧
      opening a.history.original.creditor d (outstanding o) = o := by
  rw [casesAtTransfer,List.mem_map]
  constructor
  · rintro ⟨row,mem,eq⟩
    cases row with
    | error => contradiction
    | ok n =>
      have h := Except.ok.inj eq
      change opening a.history.original.creditor d n = o at h
      rw [← h,opening_conserves]
      exact ⟨(cases_reachable a valid received other f n).mp mem,rfl⟩
  · rintro ⟨live,agrees⟩
    exact ⟨.ok _,(cases_reachable a valid received other f _).mpr live,congrArg Except.ok agrees⟩

theorem registered :
    let m := ClaimTransferConsistency.model (K := K) (P := Party) (I := Unit)
    Paragraphs.Specializes m (Paragraphs.entry ⟨.succession,0⟩).statement ∧
    Paragraphs.Specializes m (Paragraphs.entry ⟨.succession,1⟩).statement ∧
    Paragraphs.Specializes m (Paragraphs.entry ⟨.succession,2⟩).statement := by
  dsimp only
  constructor
  · exact .typeArg K (.typeArg Party (.typeArg Unit (.arg _ (.arg _ (.arg _ .direct)))))
  constructor <;> exact .typeArg K (.typeArg Party (.typeArg Unit (.arg _ (.arg _ (.arg _ .direct)))))

private def sample : Deal Nat Nat := ⟨1,2,3,50,.ordinary,⟨7,0⟩⟩
private def amounts (x : Option (ClaimTransferConsistency.Result Nat)) :=
  x.map fun r => (r.holder,r.holderLeft,r.retainedLeft)

def exampleAssessment (paid : Nat) : Assessment (File Nat Nat) Unit :=
  let terms : ChoiceOfPerformance.Alternative (Content Nat) :=
    ⟨fun x => x = .perform 100 ∨ x = .perform 200,
      ⟨.perform 100,.perform 200,by decide,Or.inl rfl,Or.inr rfl⟩,.debtor⟩
  let file : File Nat Nat := ⟨⟨1,2,terms⟩,id,⟨100,paid⟩,⟨False,False,fun _ _ => True⟩,
    ⟨.perform 100,4,.awaitingChoice,.choiceBy .debtor,.inTime (Or.inl rfl)⟩⟩
  ⟨file,⟨6,0⟩,⟨7,0⟩,()⟩

private def facts : Facts := ⟨.dated 4 4,.unsecured,.unsecured,fun _ => false,.absent⟩

example (paid : Nat) : domain (exampleAssessment paid) ∧ ready (exampleAssessment paid) sample := by
  refine ⟨⟨rfl,rfl⟩,rfl,rfl,?_,?_,?_,by decide⟩
  · change (3 : Nat) ≠ 2
    decide
  · change (3 : Nat) ≠ 1
    decide
  · change (2 : Nat) ≠ 1
    decide

example : ((casesAtTransfer (exampleAssessment 60) true 100 facts sample).map (fun row => row.map amounts)) =
    [.ok (some (3,40,0)),.ok (some (3,50,50)),.ok (some (3,50,20))] ∧
    ((casesAtTransfer (exampleAssessment 61) true 100 facts sample).map (fun row => row.map amounts)) =
    [.ok (some (3,39,0)),.ok (some (3,50,50)),.error .fractionalUnit] := ⟨rfl,rfl⟩

example : ([40,70,100,0].map fun n => amounts (opening 2 sample n)) =
    [some (3,40,0),some (3,50,20),some (3,50,50),none] ∧
    amounts (opening 2 {sample with character := .otherInseparable} 70) = some (2,70,0) :=
  ⟨rfl,rfl⟩

end Obligations.Audit.ChoiceBalanceTransfer
