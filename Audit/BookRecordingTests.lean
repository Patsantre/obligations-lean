import Audit.BookRecordingExact
namespace Obligations.Audit.BookRecording
open ClaimTransfer
variable {K P : Type}
open Formality
open Surety (Moment)

def ref : Reference Nat Nat := ⟨7,5,3,6,some [1]⟩
def facts (kind : EntryKind) (day key : Nat) : FileFacts Nat Nat :=
  { source := 7,originalForm := some .written,originalRegistry := some 8,
    agreed := ⟨5,0⟩, completeThrough := ⟨10,0⟩,
    instruments := [⟨ref,⟨5,0⟩,⟨6,0⟩,.paper true⟩],
    entries := [⟨ref,key,kind,⟨day,0⟩⟩] }

def effect (kind : EntryKind) (day key bought : Nat) (k : Knowledge) :=
  (facts kind day key).effectOn (BookAssent.deal true false .book2016)
    ⟨9,7,1,⟨bought,0⟩,k⟩ ⟨10,0⟩

theorem register : effect .registered 8 8 7 .neitherKnewNorShouldKnow = .ok .protectedThirdParty ∧
    effect .registered 8 8 8 .unresolved = .ok .registered ∧
    effect .orderToRegister 8 8 8 .unresolved = .ok .knowledgeEvidence ∧
    effect .application 8 8 9 .knewOrShouldKnow = .ok .informedThirdParty := by
  repeat' first | rfl | apply And.intro

theorem proof : ((facts .registered 8 8).review 7 (BookAssent.deal true false .book2016).proposal
      ⟨5,0⟩).map Formality.Review.status = .ok .evidenceMissing ∧
    ((facts .registered 8 8).review 7 (BookAssent.deal true false .book2016).proposal
      ⟨6,0⟩).map Formality.Review.status = .ok .compliant := by constructor <;> rfl

end Obligations.Audit.BookRecording
