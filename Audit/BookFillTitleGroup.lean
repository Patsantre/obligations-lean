import Audit.BookFillGroup
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)
variable (m : Resale Id Party) (onDay : Nat) (cut : Moment) (r : Profile)
open ClaimTransfer hiding Terms
variable (g : DealFacts Id Party) (acct : Collection Id Party d)
variable (o : Full (titleFields Id Party V))
abbrev afterTitle := outside afterIV titleRoot
variable (s : Supply Id Party (titleFields Id Party V) afterTitle)
local notation "I" => titleItem p d m onDay cut g acct V

theorem distinctTitle (k l : TitleKey) (eq : titleRoot k = titleRoot l) : k = l := by
  cases k <;> cases l <;> first | rfl | cases eq

theorem needTitle (k : TitleKey) : afterIV (titleRoot k) := by
  apply (transfers_exact ..).mp
  cases k <;> rfl

theorem primaryTitle (k : TitleKey) : titleRoot k ∈ roots := by
  have h := leader_root (titleRoot k)
  cases k <;> exact h

noncomputable def withTitle : Supply Id Party (titleFields Id Party V) afterIV :=
  insertGroup titleRoot I s

theorem title_all_ready (ok : TitleOK p d m cut g acct) :
    allReady terms xs r (withTitle p d m onDay cut g acct s) ↔ allReady terms xs r s := by
  exact (group_iff titleRoot I s distinctTitle needTitle primaryTitle (fun _ i => ready i terms xs r)).trans
    (and_iff_right (title_ready p terms xs d m onDay cut r g acct ok))

def sameDocument := atMove (document p d m cut g) = some (assignedValue d m)

theorem document_read (ok : TitleOK p d m cut g acct) :
    ∃ a, atMove (document p d m cut g) = some a := by
  obtain ⟨_,_,_,_,_,_,_,_,doc,state,h,v,_⟩ := ok.registration
  change document p d m cut g = .ok doc at h
  unfold atMove
  rw [h]
  simp [Except.toOption,v]

theorem title_group_fit (deal : ResaleOK p d m onDay cut) (ok : TitleOK p d m cut g acct)
    (known : recordedIV o .assignment = assignedValue d m) :
    (∀ k, fits (I k) terms xs r o) ↔
      sameDocument p d m cut g ∧ titleAt o = titleLedger p d m onDay cut g acct := by
  constructor
  · intro pass
    have read (k) := (title_fit p terms xs d m onDay cut r g acct o deal ok k).mp (pass k)
    obtain ⟨v,h⟩ := document_read p d m cut g acct ok
    have eq := (read .form).2 v h
    exact ⟨h.trans (congrArg some (eq.symm.trans known)),funext (fun k => (read k).1)⟩
  rintro ⟨same,e⟩ k
  refine (title_fit p terms xs d m onDay cut r g acct o deal ok k).mpr ⟨congrFun e k,?_⟩
  intro a h
  unfold sameDocument at same
  cases k <;> simp only [pin,same] at h <;> first | cases h; exact known | contradiction

theorem title_all_fit (deal : ResaleOK p d m onDay cut) (ok : TitleOK p d m cut g acct)
    (known : recordedIV o .assignment = assignedValue d m) :
    allFit terms xs r (withTitle p d m onDay cut g acct s) o ↔
    (sameDocument p d m cut g ∧ titleAt o = titleLedger p d m onDay cut g acct) ∧
      allFit terms xs r s o :=
  (group_iff titleRoot I s distinctTitle needTitle primaryTitle (fun _ i => fits i terms xs r o)).trans
    (and_congr (title_group_fit p terms xs d m onDay cut r g acct o deal ok known) Iff.rfl)

def titleTail (tail : (k : X) → V k) : (j : TitleKey ⊕ X) → titleType Id Party V j
  | .inl k => titleLedger p d m onDay cut g acct k
  | .inr k => tail k

end Obligations.Audit.BookFill
