import Audit.BookFillBlockFit
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open IndependentGuarantee
open IndependentGuarantee.GuarantorLiability (Award Interest)
open GuaranteeResponse
variable {Party : Type} [DecidableEq Party]

inductive GKey where | call | revision | assign | release | packet | hold | ending | cover
  deriving DecidableEq

def gRoot : GKey → Paragraph
  | .call => ⟨.security,12⟩
  | .revision => ⟨.security,14⟩
  | .assign => ⟨.security,15⟩
  | .release => ⟨.security,16⟩
  | .packet => ⟨.security,17⟩
  | .hold => ⟨.security,20⟩
  | .ending => ⟨.security,22⟩
  | .cover => ⟨.security,23⟩

def guarantee (P : Type) [DecidableEq P] : Block GKey where
  root := gRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (gRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .call => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .revision => ⟨String,P,inferInstance,PUnit.unit⟩
    | .assign => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .release => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .packet => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .hold => ⟨String,P,PUnit.unit⟩
    | .ending => PUnit.unit
    | .cover => PUnit.unit

variable (l : BookBank.Ledger Party) (candidate : Party)
variable (ex : Examination.Report String Party) (pause : Suspension String)
open BookBank hiding terms

def guaranteeSource : (guarantee Party).Source where
  cut i := match i with
    | .assign => approach l
    | .hold => resume l
    | _ => cut l
  known i := if i = .hold then resume l else cut l
  facts
    | .call => (demandCase l true).history
    | .revision => (stateCase l).history
    | .assign => (assignmentCase l candidate).history
    | .release => (releaseCase l).history
    | .packet => (packetCase l).history
    | .hold => (holdCase l (resume l) ex pause).history
    | .ending => (endCase l).history
    | .cover => (coverCase l).history

end Obligations.Audit.BookFill
