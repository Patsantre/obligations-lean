import Audit.BookSalesCases
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Events
variable (p : ConsecutivePayments Id P) (rows : List (Notice Id))
  (cut : Moment) (day limit : Nat)

structure Summary (Id P : Type) where
  base : PostedPayments Id P
  first : Lot
  tail : List Lot
  amount : Nat

namespace Summary
variable (s : Summary Id P)
def lots := s.first :: s.tail
def pool := accounts s.base p.suretyPayment.day
def split := splitAll (pool p s) s.lots
def grouped := receive s.base s.first.sold.day (split p s)
def posted := applyLots s.base (pool p s) s.lots
def row : Events.Sale Id := ⟨debtOf p,p.suretyPayment.day,s.first.sold,day,split p s⟩
end Summary

def validTerms (o : PostedPayments Id P) := o.file.terms.check.toOption.isSome

def calculate : Option (Summary Id P) :=
  p.post.toOption.bind fun o =>
  (readLots rows (debtOf p) p.suretyPayment.day cut day).bind fun lots =>
  lots.head?.bind fun x =>
  let b := accounts o p.suretyPayment.day
  let all := lots.all fun y => decide (limit < y.sold.day ∧ accounts o y.sold.day = b)
  let d := splitAll b lots
  let due := fun z : PostedPayments Id P => z.file.collectiblePrincipal day p.demand none p.imputation
  (due (applyLots o b lots)).toOption.bind fun n =>
  if validTerms o && decide (cut.day ≤ day) && all &&
      decide ((due (receive o x.sold.day d)).toOption = some n)
  then some ⟨o,x,lots.drop 1,n⟩ else none

structure Checked (s : Summary Id P) : Prop where
  post : p.post = .ok s.base
  read : readLots rows (debtOf p) p.suretyPayment.day cut day = some s.lots
  valid : s.base.file.terms.check = .ok ()
  ended : cut.day ≤ day
  stable : ∀ x ∈ s.lots, limit < x.sold.day ∧ accounts s.base x.sold.day = Summary.pool p s
  final : (Summary.posted p s).file.collectiblePrincipal day p.demand none p.imputation = .ok s.amount
  aggregate : (Summary.grouped p s).file.collectiblePrincipal day p.demand none p.imputation = .ok s.amount

private theorem toOk {α ε : Type} {v : Except ε α} {x : α} (e : v.toOption = some x) : v = .ok x := by
  cases v <;> simp [Except.toOption] at e
  exact congrArg Except.ok e

theorem calculate_exact (s : Summary Id P) :
    calculate p rows cut day limit = some s ↔ Checked p rows cut day limit s := by
  unfold calculate
  constructor
  · simp only [Option.bind_eq_some]
    rintro ⟨o,post,lots,read,x,head,n,final,ok⟩
    cases lots with
    | nil => contradiction
    | cons y ys =>
      have eq : y = x := Option.some.inj head
      subst x
      split at ok
      · next h =>
        cases ok
        simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
        obtain ⟨⟨⟨terms,ended⟩,stable⟩,due⟩ := h
        refine ⟨toOk post,read,?_,ended,stable,toOk final,toOk due⟩
        unfold validTerms at terms
        cases e : o.file.terms.check with
        | error _ => rw [e] at terms; contradiction
        | ok u => cases u; rfl
      contradiction
  intro h
  have stable : s.lots.all (fun y => decide (limit < y.sold.day ∧
      accounts s.base y.sold.day = Summary.pool p s)) = true :=
    List.all_eq_true.mpr (fun x mem => decide_eq_true (h.stable x mem))
  rw [h.post,h.read]
  simp only [Except.toOption,Option.bind]
  change ((Summary.posted p s).file.collectiblePrincipal day p.demand none p.imputation).toOption.bind _ = _
  rw [h.final]
  simp only [Except.toOption,Option.bind]
  split
  · cases s; rfl
  next bad =>
    apply False.elim
    apply bad
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨by unfold validTerms; rw [h.valid]; rfl,h.ended⟩,stable⟩,congrArg Except.toOption h.aggregate⟩

end Obligations.Audit.BookFill.Sales
