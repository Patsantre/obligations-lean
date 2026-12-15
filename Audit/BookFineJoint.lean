import Audit.BookFine
namespace Obligations.Audit.BookFine
open Consistency Composition Paragraphs RegistryIdentity BookReadings BookSanctions
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : BookSanctions.Case K P)

def sheet (x : Option Nat) (award : Bool) :=
  if award then x else some q.terms.court.accrued.amount

def possible (x : Option Nat) :=
  ∃ localRows, Witness (registry (refs q) (plan q) (fun _ => True)) (date q) (sheet q x,localRows)

theorem document_exact (ok : BookSanctions.valid q) (x : Option Nat) :
    (∀ y, document q = some y → x = y) ↔
      (q.terms.record = none ∨ ∃ n, (hearing q).readFiled (file q) = .ok n ∧ x = some n) := by
  cases h : q.terms.record with
  | none => simp [document,h]
  | some doc =>
    obtain no|⟨n,read⟩ := ok.2.2.2.1
    · rw [h] at no; contradiction
    simp [document,h,read,Except.toOption]

theorem range_exact (ok : BookSanctions.valid q) (x : Option Nat) :
    possible q x ↔ allowed q x := by
  constructor
  · rintro ⟨rows,w⟩
    have all := RegistryIdentity.extract (refs q) (book q) _ _ (_,rows) w
    obtain ⟨u,_,baseFit⟩ := all (index (refs q) .basis) ⟨_,rfl,rfl⟩
    obtain ⟨v,read,fit⟩ := all (index (refs q) .review) ⟨_,rfl,rfl⟩
    change Option Nat at v
    have same : x = v := fit .review rfl rfl true _ rfl
    subst v
    refine ⟨read.1,(document_exact q ok x).mp ?_⟩
    exact fun y h => baseFit .basis rfl rfl true y h
  · intro choice
    have fixed := tariff_ok q ok
    have review := decision q x choice
    have left : ParagraphFields.extendsReport (sheet q x) (source q (some q.terms.court.accrued)) := by
      rintro (_|_) v hit
      · exact Option.some.inj hit
      · exact (document_exact q ok x).mpr choice.2 v hit
    have right : ParagraphFields.extendsReport (sheet q x) (reviewed q x) := by
      rintro (_|_) v hit <;> exact Option.some.inj hit
    apply (RegistryIdentity.exact (refs q) (book q) _ _ _).mpr
    rintro _ ⟨i,rfl,_⟩
    cases i with
    | basis | clause | amount =>
      refine ⟨some q.terms.court.accrued,fixed,?_⟩
      rintro (_|_|_|_) eq _ <;> first | exact left | skip
      have bad : (4 : Nat) = 1 := congrArg (fun u => (number (refs q) u).2.val) eq
      contradiction
    | review =>
      refine ⟨x,review,?_⟩
      rintro (_|_|_|_) eq _ <;> first | exact right | skip
      all_goals
        have bad : (1 : Nat) = 4 := congrArg (fun u => (number (refs q) u).2.val) eq
        contradiction

theorem certified (ok : BookSanctions.valid q) :
    works (refs q) (plan q) (fun b => b = input q) q.reading := by
  rw [BookPins.works_exact _ _ _ _ (fun _ => none)]
  rintro b rfl
  obtain ⟨x,w⟩ := exists_choice q ok
  obtain ⟨rows,h⟩ := (range_exact q ok x).mpr w
  exact ⟨BookFine.valid q ok,(BookPins.certificate_iff _ _ _ (fun _ => True)
    (fun _ => none) (BookFine.valid q ok)).mpr ⟨(_,rows),h⟩⟩

end Obligations.Audit.BookFine
