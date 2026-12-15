import Audit.BookRevisionAgreement
namespace Obligations.Audit.BookRevision
open IndependentGuarantee IndependentGuarantee.Variation
variable {K P A : Type}

open BookCashBankTests (L over)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def dossier (powers : List (ReservedPower String)) (action : Change String)
    (medium : Medium) (retro : Bool) : File String String :=
  {original := {BookBank.document (L over) with reservedPowers := powers}
   givenToPrincipal := some ⟨12,1⟩
   caseData := {sentOn := some 12}
   events := [
     ⟨⟨13,2⟩,.notice ⟨"р",action,⟨"г","банк","фонд",⟨13,1⟩,medium,none,true,true⟩,
       .reserved,.laterDemands⟩⟩,
     ⟨⟨14,2⟩,.assent ⟨"р",.beneficiary,⟨"г","фонд","банк",⟨14,1⟩,.paper,none,true,true⟩,true,false⟩⟩,
     ⟨⟨15,2⟩,.assent ⟨"р",.principal,⟨"г","наследник","банк",⟨15,1⟩,.paper,none,true,true⟩,true,retro⟩⟩]}

def first (p : List (ReservedPower String)) (m : Medium) :=
  ((dossier p (.amount (.fixed 600)) m false).stateAt ⟨13,2⟩).map
    (fun s => s.decisions.head?.map Prod.snd)

theorem form :
    first [] .paper = .ok (some .noPower) ∧
    first [{scope := .reduceFixed}] .paper = .ok (some .noPower) ∧
    first [{scope := .changeAmount}] .oral = .ok (some .wrongForm) ∧
    first [{scope := .changeAmount,form := some .oral}] .oral = .ok (some .accepted) ∧
    first [{scope := .changeAmount,withAssent := true}] .paper =
      .ok (some .awaitingBeneficiary) := by
  repeat' first | apply And.intro | rfl

def snapshot (stop retro : Bool) (atDay known : Moment) :=
  let p : ReservedPower String :=
    {scope := if stop then .revoke else .changeAmount,withAssent := true}
  let f := dossier [p] (if stop then .revoke else .amount (.fixed 600)) .paper retro
  (f.stateAt known).map fun s =>
    ((s.external atDay).map Terms.quantity,(s.internal atDay known).map Terms.quantity)

theorem timeline :
    snapshot false false ⟨14,1⟩ ⟨15,2⟩ = .ok (some (.fixed 400),some (.fixed 400)) ∧
    snapshot false false ⟨14,2⟩ ⟨15,2⟩ = .ok (some (.fixed 600),some (.fixed 400)) ∧
    snapshot false true ⟨14,2⟩ ⟨15,1⟩ = .ok (some (.fixed 600),some (.fixed 400)) ∧
    snapshot false true ⟨14,2⟩ ⟨15,2⟩ = .ok (some (.fixed 600),some (.fixed 600)) ∧
    snapshot true false ⟨14,2⟩ ⟨14,2⟩ = .ok (none,some (.fixed 400)) ∧
    snapshot true false ⟨15,2⟩ ⟨15,2⟩ = .ok (none,none) := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookRevision
