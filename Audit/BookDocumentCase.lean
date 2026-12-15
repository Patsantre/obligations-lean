import Audit.BookDocumentFields
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)

variable (onDay : Nat) (d : Surety.Distribution) {X : Type} {V : X → Type}
  (rows : Supply String Party V missing)
local notation "B" => receive out onDay d
local notation "D" => rest terms rows
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D

theorem sameIds (run : p.post = .ok out) :
    (B).file.loan.id = p.opening.loan.id ∧ (B).file.terms.id = p.opening.terms.id := by
  obtain ⟨_,_,_,_,_,eq⟩ := BookChronology.posted p out run
  rw [eq]
  exact ⟨rfl,rfl⟩

def make (run : p.post = .ok out) (before : due p p.opening = .ok a)
    (after : due p (first p) = .ok b) (ord : b ≤ a)
    (now : (B).file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows rows)
    (good : works R (BookColumns.plan R W) (histories cut day) q.reading) : Identity.Case String Party q.reading :=
  ⟨_,V,p,B,a,b,other,cut,day,amount,terms,rows,(sameIds p out onDay d run).1,
    (sameIds p out onDay d run).2,before,after,ord,now,fixed,good⟩

end Obligations.Audit.BookFill.Documents
