import Audit.BookSanctionExact
import Audit.BookPinsScope
namespace Obligations.Audit.BookFine
open Consistency Composition Paragraphs RegistryIdentity BookReadings BookSanctions
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : BookSanctions.Case K P)

def base := (hearing q).tariffAssessment (tariff q)
def input : Assessment Unit Unit := ⟨(),q.interest.cut,q.interest.knownThrough,()⟩

inductive Tag where | basis | clause | amount | review

def refs (t : Tag) : Reference Unit Unit :=
  let p : Paragraph := match t with
    | .basis => ⟨.security,1⟩
    | .clause => ⟨.security,2⟩
    | .amount => ⟨.security,3⟩
    | .review => ⟨.security,4⟩
  let cut := match t with
    | .review => q.interest.cut
    | _ => (base q).cut
  ⟨p,(),(),cut,q.interest.knownThrough⟩

structure Setup (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : (instanceAt p args).History

def anchor (s : Slot (refs q)) : Paragraph :=
  match number (refs q) s with
  | ⟨.security,⟨1,_⟩⟩ => ⟨.security,1⟩
  | _ => ⟨.security,4⟩

theorem num (s : Slot (refs q)) : number (refs q) s = anchor q s := by
  obtain ⟨k,i,h⟩ := s
  subst k
  cases i <;> rfl

def setup (s : Slot (refs q)) : Setup (number (refs q) s) :=
  (num q s).symm ▸ (show Setup (anchor q s) from by
    unfold anchor
    split
    · exact ⟨⟨K,inferInstance,P,PUnit.unit⟩,(base q).history⟩
    · exact ⟨PUnit.unit,q.terms.court⟩)

def document := match q.terms.record with
  | none => none
  | some _ => ((hearing q).readFiled (file q)).toOption.map some

def source (o : Option Penalty.Accrued) (award : Bool) : Option (Option Nat) :=
  if award then document q else some (o.map (·.amount))

def reviewed (x : Option Nat) (award : Bool) : Option (Option Nat) :=
  if award then some x else some (some q.terms.court.accrued.amount)

def plan : Plan (refs q) Unit Bool (fun _ => Option Nat) where
  args s := (setup q s).args
  facts s _ := (setup q s).facts
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true
  write i := by
    cases i
    · exact source q
    · exact source q
    · exact source q
    · exact reviewed q

abbrev book := data (refs q) (plan q)
abbrev date := assess (input q) q.reading

theorem valid (ok : BookSanctions.valid q) : validAt (refs q) (plan q) (input q) q.reading := by
  obtain ⟨h,t⟩ := (CourtAwardEvidence.facts_exact ..).mp ok.2.1
  intro i _
  constructor
  · cases i <;> first | exact h | exact t
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

end Obligations.Audit.BookFine
