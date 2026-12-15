import Audit.BookSparseBankProtected
import Audit.BookBankGapTests
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace BankRevision
open BookBankGap
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
variable (c : BookBankGap.Case) (d : Int)
open Revision Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
    (rule : PolicyByFacts) (base : Question → Reply) (required : Question → Prop)

def together (ds : I → Int) :=
  ∃ g, sound g ∧ ∀ i, ∃ o, runs (plans c (ds i)) g o

theorem difference (g : Question → Reply) (s : sound g)
    (o : Ledger Amount Unit) (r : runs (plans c d) g o) :
    ∃ (x : Shares) (v : Nat × Nat), g (lossQ c) = put (lossQ c) x ∧
      g (chargeQ c) = put (chargeQ c) v ∧ (x.bank : Int) - v.2 = d := by
  have fit : unified (rows c d) (fun _ => True) g :=
    ⟨g,_,s,fun _ _ => rfl,fun i _ => (project c d g o).mp r i⟩
  obtain ⟨x,v,⟨_,_,e⟩,a,b⟩ := read _ _ _ _ fit
  exact ⟨x,v,a trivial,b trivial,e d rfl⟩

theorem unique (ds : I → Int) (h : together c ds) (i j : I) : ds i = ds j := by
  obtain ⟨g,s,all⟩ := h
  obtain ⟨o,ri⟩ := all i
  obtain ⟨p,rj⟩ := all j
  obtain ⟨x,v,a,b,e⟩ := difference _ _ _ s o ri
  obtain ⟨y,w,l,r,f⟩ := difference _ _ _ s p rj
  cases put_inj (a.symm.trans l)
  cases put_inj (b.symm.trans r)
  exact e.symm.trans f

theorem alternatives (h : Atlas.serves P B k rule base) :
    improved (fun _ => False) base (plans fixedShares (-1)) P B k rule ∧
    improved (fun _ => False) base (plans fixedShares (-9)) P B k rule ∧
    ¬ together fixedShares (fun i : Bool => if i then -1 else -9) := by
  refine ⟨(real_choices _ _ _ _ _ _ h).mpr (.inl rfl),
    (real_choices _ _ _ _ _ _ h).mpr (.inr rfl),?_⟩
  exact fun bad => (by decide : (-1 : Int) ≠ -9) (unique _ _ bad true false)

theorem any_registry :
    ∃ rule base, Atlas.serves P B k rule base ∧
      (∀ d, improved (fun _ => False) base (plans fixedShares d) P B k rule ↔ d = -1 ∨ d = -9) ∧
      ¬ together fixedShares (fun i : Bool => if i then -1 else -9) := by
  obtain ⟨rule,base,h,_⟩ := universal_extension P B k
  exact ⟨rule,base,h,fun d => real_choices d P B k rule base h,
    (alternatives P B k rule base h).2.2⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
