import Audit.BookInheritanceTests
import Obligations.ContractTransferExamples
namespace Obligations.Audit.BookPackage
open ContractTransfer
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P]

open Lean in
elab "packageImpl%" : term => do
  let n := Name.num `_private.Obligations.ContractTransfer 0 ++
    `Obligations.ContractTransfer.Case.resolve
  return mkConst n [ ]

abbrev resolve := packageImpl%

theorem exclusive (d : Decision K) (id : K) : d.moves id = true → d.voidFor id = false := by
  cases h : d.status <;> simp [Decision.moves,Decision.voidFor,h] <;> intro ha <;> simp [ha]

def read (c : Case K P I) (start asOf : Moment)
    (invalid : List K) (exempt : Bool) : Except Issue (Decision K) := do
  if invalid.isEmpty then return ⟨.replaced,some start,[],exempt⟩
  let bad := invalid.eraseDups
  let void := Decision.mk .invalid (some start) bad exempt
  let some e := c.severability | return void
  if e.ref != c.agreement.ref || !e.invalidTerms.all bad.contains || !bad.all e.invalidTerms.contains then return void
  let some separate := e.survives.atTime asOf | throw .severabilityEvidence
  return if separate && ((c.source.credits.map (fun x => x.origin.claim.id)) ++ c.source.duties.map (fun x => x.source.claim.id) ++ c.source.powers.map Power.id).any (fun id => !bad.contains id) then ⟨.severed,some start,bad,exempt⟩ else void

theorem shape (c : Case K P I) (start known : Moment) (bad : List K) (ex : Bool)
    (d : Decision K) (ok : resolve c start known bad ex = .ok d) :
    d.disposition = some start ∧ d.leaseWithoutConsent = ex ∧
    ((d.status = .replaced ∧ d.defective = []) ∨ d.status = .invalid ∨
     (d.status = .severed ∧ d.defective = bad.eraseDups)) := by
  change read c start known bad ex = .ok d at ok
  unfold read at ok
  simp only [pure,Except.pure,bind,Except.bind] at ok
  repeat' first | split at ok | contradiction | (cases ok; simp)

theorem partition (c : Case K P I) (start known : Moment) (bad : List K) (ex : Bool)
    (d : Decision K) (ok : resolve c start known bad ex = .ok d) (id : K) :
    d.moves id = !d.voidFor id := by
  rcases (shape c start known bad ex d ok).2.2 with ⟨h,e⟩|h|⟨h,e⟩ <;>
    simp [Decision.moves,Decision.voidFor,h, *]

end Obligations.Audit.BookPackage
