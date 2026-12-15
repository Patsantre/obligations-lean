import Audit.BookSuretyBridge
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
local notation "A" => addr p cut day
local notation "T" => table p out a b other cut day amount
local notation "H₁" => pair p a b
variable (xs : Lawsuits Id Party) (r : Profile)
open ParagraphFields (extendsReport)

def expand (o : BookChronology.Sheet) : Ledger
  | .credit => o .credit
  | .excess => o .excess
  | .repeated => o .repeated
  | .closing => some (b - min p.suretyPayment.amount b)
  | .untouched => some other
  | .surviving => o .surviving

theorem inverse (o : BookChronology.Sheet) : project (expand p b other o) = o := by
  funext k
  cases k <;> rfl

variable (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b) (ord : b ≤ a)

theorem extends_once (o : BookChronology.Sheet) (u : Ledger) :
    (possible p out a b other cut day amount xs r u ∧ project u = o) ↔
      accepted p out a b cut day amount xs r o ∧ u = expand p b other o := by
  rw [preserving p out a b other cut day amount xs r run before after ord]
  constructor
  · rintro ⟨⟨w,c,d⟩,rfl⟩
    refine ⟨w,?_⟩
    funext k
    cases k <;> first | rfl | exact c | exact d
  rintro ⟨w,rfl⟩
  rw [inverse]
  exact ⟨⟨w,rfl,rfl⟩,rfl⟩

theorem program (sequence : p.suretyPayment.day ≤ cut.day) (ended : cut.day ≤ day)
    (balanceOK : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount) :
    works A (BookColumns.plan A T) (histories cut day) r ∧
    ∀ files : Lawsuits Id Party,
      let answers := possible p out a b other cut day amount files r
      let actualClaims := claims p out cut day files
      let t := summaryOf out cut day files
      (∀ o, answers o ↔ ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = record p a b other n) ∧
      (∀ v, actualClaims = .ok v ↔ ∃ n, v = result out.file n ∧
        ∀ o, answers o ↔ o = record p a b other n) ∧
      ((∃ err, actualClaims = .error err) ↔
        ∃ u v, answers u ∧ answers v ∧ u .surviving ≠ v .surviving) := by
  refine ⟨(works_exact p out a b other cut day amount r ord).mpr
    (last p out a b run before after),?_⟩
  intro files
  let t := summaryOf out cut day files
  have v := (summary_ok out cut day files).2
  have d := decision_exact out.file cut day files amount p.demand p.imputation (BookChronology.posted p out run).1
    ended balanceOK t (summary_ok out cut day files).1
  have le : lo amount t ≤ hi amount t := ((range cut day amount t _).mp (endpoints cut day amount t v).1).2
  have all (o : Ledger) : possible p out a b other cut day amount files r o ↔
      ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = record p a b other n := by
    rw [exact_result _ _ _ _ _ _ _ _ _ _ ord, and_iff_right (last p out a b run before after)]
    simp only [docket,range,t]
  refine ⟨all,?_,?_⟩
  · intro y
    dsimp only [claims]
    rw [d]
    constructor
    · intro h
      unfold decision at h
      split at h
      · rename_i e
        refine ⟨_,(Except.ok.inj h).symm,fun o => ?_⟩
        rw [all]
        constructor
        · rintro ⟨m,⟨a₁,a₂⟩,rfl⟩
          rw [show m = lo amount t by omega]
        exact fun eq => ⟨_,⟨Nat.le_refl _,le⟩,eq⟩
      split at h <;> contradiction
    rintro ⟨n,rfl,sole⟩
    have forced (m) (l : lo amount t ≤ m) (u : m ≤ hi amount t) : m = n := by
      have e := (sole (record p a b other m)).mp ((all _).mpr ⟨m,⟨l,u⟩,rfl⟩)
      exact Option.some.inj (congrFun e .surviving)
    have l := forced _ (Nat.le_refl _) le
    have u := forced _ le (Nat.le_refl _)
    rw [decision,if_pos (l.trans u.symm),l]
  · have old := ((BookChronology.program p out a b cut day amount r run before after ord sequence ended balanceOK).2 files).2.2.1
    rw [old]
    constructor
    · rintro ⟨x,y,hx,hy,ne⟩
      have lift (z) (w : accepted p out a b cut day amount files r z) :=
        ((extends_once p out a b other cut day amount files r run before after ord z _).mpr ⟨w,rfl⟩).1
      exact ⟨_,_,lift x hx,lift y hy,ne⟩
    rintro ⟨x,y,hx,hy,ne⟩
    have drop (z) (w : possible p out a b other cut day amount files r z) :=
      ((preserving p out a b other cut day amount files r run before after ord z).mp w).1
    exact ⟨_,_,drop x hx,drop y hy,ne⟩

end Obligations.Audit.BookSuretyPayment
