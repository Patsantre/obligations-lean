import Audit.PaymentKnowledgeProof

namespace Obligations.Audit.PaymentKnowledgeRegistry
open Consistency Composition RegistryIdentity RegistryEvidence PaymentKnowledge
open SettlementPaths SettlementSeries LocalVariants Paragraphs
variable {I J : Type} [DecidableEq I] [DecidableEq J]
  (xs : Archive I) (n : I → Option Nat) (who : J → I) (whenAt : J → Date)
  (a : Date)

def refs (j : J) : Reference I Unit :=
  ⟨⟨.termination,1⟩,who j,(),(whenAt j).cut,(whenAt j).knownThrough⟩

theorem num (s : Slot (refs who whenAt)) :
    number (refs who whenAt) s = ⟨.termination,1⟩ := by
  obtain ⟨k,j,h⟩ := s
  subst k
  rfl

structure Setup (I : Type) (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : Archive I → (instanceAt p args).History
  reading : (instanceAt p args).Reading

def event (p : DocumentArchive.Line I) := p.claim.atTime

def extract (i : I) := BalanceHistory.amount (DocumentArchive.unique (xs.map Notice.body)) i

theorem projection (s : Date) (i : I) :
    extract (slice event xs s.cut s.knownThrough) i = paid xs s i := by
  have eq : (slice event xs s.cut s.knownThrough).map Notice.body =
      DocumentArchive.visible (archive xs s.knownThrough) s.cut := by
    unfold slice archive DocumentArchive.visible
    induction xs with
    | nil => rfl
    | cons d xs ih =>
      cases h : s.cut.before d.body.claim.atTime <;> cases b : s.knownThrough.before d.received <;>
        simp [List.filter,visible,event,h,b] at ih ⊢ <;> exact ih
  unfold extract
  rw [eq]
  rfl

def setup (s : Slot (refs who whenAt)) : Setup I (number (refs who whenAt) s) :=
  let i := s.val.2.1
  (num who whenAt s).symm ▸ (⟨PUnit.unit,fun ys => ⟨⟨(n i).getD 0,0⟩,extract ys i,.only .first⟩,()⟩ :
    Setup I ⟨.termination,1⟩)

def data : Data (refs who whenAt) (Archive I) Unit J (fun _ => Option Nat) where
  args s := (setup n who whenAt s).args
  facts s ys := (setup n who whenAt s).facts ys
  reading s _ := (setup n who whenAt s).reading
  active j _ := (n (who j)).isSome
  write j x k := if j = k then some (some (x (.debt .first))) else none

def book := bounded event (refs who whenAt) (data n who whenAt)

def assessment : Assessment (Archive I) Unit := ⟨xs,a.cut,a.knownThrough,()⟩

def net (j : J) := ledger (n (who j)) (paid xs (whenAt j) (who j)) .closing

theorem aligned (j : J) :
    inputs (refs who whenAt) (book n who whenAt) (assessment xs a) (index (refs who whenAt) j) =
      pay ((n (who j)).getD 0) (whenAt j) (paid xs (whenAt j) (who j)) := by
  rw [← projection]
  rfl

end Obligations.Audit.PaymentKnowledgeRegistry
