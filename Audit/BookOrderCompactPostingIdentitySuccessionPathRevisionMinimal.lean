import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionDetect
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)

theorem inUnion {A : Type} (x : A) (a b : List A) : x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

theorem sameBase (h : declared old new reg plan) (k : covers old new plan) (c : Card P) :
    c ∈ base old new (detect old new) ↔ c ∈ base old new plan := by
  simp only [base,inUnion,List.mem_filter]
  cases a : amountFor (detect old new) (code c.target) with
  | some n =>
    rw [listed _ _ _ _ h _ n (k _ (selected _ _ _ a))]
  | none =>
    cases b : amountFor plan (code c.target) with
    | none => rfl
    | some n =>
      obtain ⟨f,e,u,w,r⟩ := redundant _ _ _ _ h _ n (selected _ _ _ b) a k
      obtain ⟨g,G⟩ := h.2
      have l := selected _ _ _ b
      obtain ⟨p,t,_,_,v⟩ := h.1 _ l
      change reg (code c.target) = some (.sequence p) at t
      rw [e] at t
      cases t
      change (resize f n).source ∈ obligations new at v
      rw [r] at v
      have m := G.1 _ v
      rw [w] at m
      constructor
      · rintro (z|⟨z,_⟩)
        · exact .inl z
        rw [G.1 _ z] at m
        exact .inl ((Option.some.inj m).symm ▸ u)
      rintro (z|⟨_,bad⟩)
      · exact .inl z
      contradiction

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

theorem mandatory (f : Source files → String)
    (h : linked files watch eqs js qs es old new reg plan f) : covers old new plan := by
  rintro ⟨d,n⟩ m
  obtain ⟨x,u,y,v,rfl,e,diff,rfl⟩ := (detects ..).mp m
  have a := (catalogPair _ _ _ _ _ _ _ _ _ _ _ h x y u v e.symm).2
  cases b : amountFor plan (code x.target) with
  | none => rw [b] at a; exact False.elim (diff a.symm)
  | some n =>
    rw [b] at a
    change y.face = n at a
    rw [a]
    exact selected _ _ _ b

theorem canonicalLinks (f : Source files → String)
    (h : linked files watch eqs js qs es old new reg plan f) :
    linked files watch eqs js qs es old new reg (detect old new) f := by
  have k := mandatory _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨d,⟨g,G⟩,s⟩ := h
  have eq := sameBase _ _ _ _ d k
  refine ⟨reduced _ _ _ _ d k,⟨g,?_⟩,fun x => (eq _).mpr (s x)⟩
  simp only [faithful,inUnion,eq] at G ⊢
  exact G

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
