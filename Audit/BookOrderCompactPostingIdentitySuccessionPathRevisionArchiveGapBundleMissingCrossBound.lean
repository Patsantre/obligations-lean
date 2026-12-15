import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossRestriction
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
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross


namespace Family

theorem boundedTest {I A : Type} (pool : List A) (rule : A → I → Prop)
    (test : ∀ xs : List I, xs.length ≤ pool.length → ∃ p ∈ pool, ∀ i ∈ xs, rule p i) :
    ∃ p ∈ pool, ∀ i, rule p i := by
  induction pool with
  | nil =>
    obtain ⟨_,m,_⟩ := test [] (Nat.le_refl _)
    cases m
  | cons p ps ih =>
    by_cases h : ∀ i, rule p i
    · exact ⟨p,.head _,h⟩
    obtain ⟨i,bad⟩ := Classical.not_forall.mp h
    have short (xs : List I) (k : xs.length ≤ ps.length) : ∃ q ∈ ps, ∀ j ∈ xs, rule q j := by
      obtain ⟨q,m,w⟩ := test (i::xs) (Nat.succ_le_succ k)
      rcases List.mem_cons.mp m with rfl|u
      · exact False.elim (bad (w i (.head _)))
      exact ⟨q,u,fun j v => w j (.tail _ v)⟩
    obtain ⟨q,m,k⟩ := ih short
    exact ⟨q,.tail _ m,k⟩

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


abbrev View := (Source files → String) × (J → Amounts)

def candidatesFor :=
  (Packet.bindings files watch eqs js qs es (cs start)).bind fun f =>
    (FiniteConsistency.enumerate (fun j => outcomes (files j)) (fun _ _ _ => 0) js).map
      (fun amounts => (f,amounts))

def fitsPacket (p : View files) (i : I) :=
  (cs i).admitted files watch eqs js qs es p.1 ∧
  ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
    (∀ e, check (eqs e) (fun j => answer (vs j)) = true) ∧
    (fun j => answer (vs j)) = p.2 ∧
    ∀ b, inHistory files p.1 watch js ((cs i).frame b) vs (cs i).areas

theorem liftView (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (ok : feasible files watch eqs js qs es cs (start :: ids)) :
    ∃ p ∈ candidatesFor files watch eqs js qs es cs start,
      ∀ i ∈ ids, fitsPacket files watch eqs js qs es cs p i := by
  obtain ⟨f,u,_,vs,a,b,t⟩ := ok
  have name := (Packet.bindings105 files watch eqs js qs es (cs start) cj cq ce f).mpr
    (u ⟨start,.head _⟩)
  obtain ⟨g,m,h⟩ := FiniteConsistency.complete (fun j => outcomes (files j)) (fun _ _ _ => 0)
    js (fun j => answer (vs j)) (fun j _ => (outcomes_exact ..).mpr ⟨_,a j,rfl⟩)
  have e : (fun j => answer (vs j)) = g := funext fun j => h j (cj j)
  refine ⟨(f,g),(Consistency.Composition.member_bind ..).mpr
    ⟨f,name,List.mem_map.mpr ⟨g,m,rfl⟩⟩,?_⟩
  intro i r
  let k : {i // i ∈ start :: ids} := ⟨i,.tail _ r⟩
  exact ⟨u k,vs,a,b,e,t k⟩
end Family

end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
