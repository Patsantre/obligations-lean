import Audit.RemittanceTurnover
import Audit.Paragraphs

namespace Obligations.Audit.PairTurnover
open ClaimTransfer Bargain Consistency AssignmentTurnoverConsistency
open Surety (Moment)
variable {K P I A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I] {face : Nat}

theorem registered : Paragraphs.Specializes (model K P I A face)
    (Paragraphs.entry ⟨.succession,9⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

variable (f : File K P I) (s : ChainState K P face) (ev : List (Attribution K P)) (known : Moment)

def belongs (row : K × AtOld) :=
  s.collectionParties.lookup row.1 == some (f.claim.creditor,f.proposal.move.toParty)

def slice : Account K P face := {s.account with atOld := s.account.atOld.filter (belongs f s)}

def compute := pairTurnover s f.proposal.id f.claim.id f.claim.creditor f.proposal.move.toParty
  f.collectionRule ev known

theorem projection : compute f s ev known = turnover (slice f s) f ev known := by
  let add := fun (t : Turnover) (r : K × AtOld) => t.addLot f.collectionRule f.proposal.id
    f.claim.id r.1 f.claim.creditor f.proposal.move.toParty r.2 ev known
  suffices ∀ (rows : List (K × AtOld)) (a : Turnover),
      rows.foldlM (fun t r => if belongs f s r then add t r else pure t) a =
        (rows.filter (belongs f s)).foldlM add a from this s.account.atOld {}
  intro rows
  induction rows with
  | nil => intro a; rfl
  | cons r rs ih =>
    intro a
    cases b : belongs f s r <;> simp only [List.foldlM_cons,List.filter,b,if_true,
      Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
    · exact ih a
    · cases add a r <;> first | rfl | apply ih

def reports (id : K) :=
  ((ev.filter (fun e => e.deal == f.proposal.id && e.right == f.claim.id &&
    e.receipt == id && e.collector == f.claim.creditor && e.beneficiary == f.proposal.move.toParty &&
    !known.before e.knownOn)).map Attribution.qualified).eraseDups

def facts : History K P I face := ⟨f,slice f s,ev,fun id => (reports f ev known id).head?⟩

theorem valid (cut : Moment) (o : Turnover) (ok : compute f s ev known = .ok o) :
    (model K P I A face).admissible ⟨facts f s ev known,cut,known,()⟩ := by
  rw [projection] at ok
  intro id lot mem
  have good : RemittanceTurnover.receiptResult f ev known (id,lot) ≠ .error .receiptEvidence := by
    intro bad
    have err := (RemittanceTurnover.turnover_evidence_error_iff f (slice f s) ev known).mpr
      ⟨_,mem,bad⟩
    rw [ok] at err
    contradiction
  change reports f ev known id = (reports f ev known id).head?.toList ∧
    ∀ n, (reports f ev known id).head? = some n → n ≤ lot.possibleAssigned
  simp only [RemittanceTurnover.receiptResult,Turnover.addLot,bind,Except.bind,pure,Except.pure] at good
  unfold reports
  generalize (List.map Attribution.qualified _).eraseDups = xs at good ⊢
  cases xs with
  | nil => simp
  | cons n rest =>
    cases rest with
    | nil =>
      by_cases over : n > lot.possibleAssigned
      · simp [over] at good
      · simp [Nat.le_of_not_gt over]
    | cons => exact False.elim (good rfl)

def Certified (A : Type) (cut : Moment) (o : Turnover) :=
  let a : Assessment (History K P I face) Unit := ⟨facts f s ev known,cut,known,()⟩
  let m := model K P I A face
  m.admissible a ∧ Composition.Witness m a (f.claim.creditor,f.proposal.move.toParty,o)

theorem exact (cut : Moment) (o : Turnover) :
    compute f s ev known = .ok o ↔ Certified f s ev known A cut o := by
  let a : Assessment (History K P I face) Unit := ⟨facts f s ev known,cut,known,()⟩
  have determines (x : P × P × Turnover) (h : (model K P I A face).admissible a)
      (w : Composition.Witness (model K P I A face) a x) :
      compute f s ev known = .ok x.2.2 := by
    rw [projection,w.1.2.2.1]
    exact turnover_result a.history known h
  constructor
  · intro ok
    have h := valid (A := A) f s ev known cut o ok
    obtain ⟨⟨old,new,out⟩,w⟩ := turnover_realizable a h
    have e : o = out := Except.ok.inj (ok.symm.trans (determines _ h w))
    have l : old = f.claim.creditor := w.1.1
    have r : new = f.proposal.move.toParty := w.1.2.1
    subst old new out
    exact ⟨h,w⟩
  · exact fun h => determines _ h.1 h.2

end Obligations.Audit.PairTurnover
