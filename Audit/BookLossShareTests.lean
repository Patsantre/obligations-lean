import Audit.BookLossShareTable
namespace Obligations.Audit.BookLossShare
open PluralObligation Recourse
open BookMatrix (drop fill erase plus minus fill_spec single point le_total)
variable {n face : Nat}

def third := Division.equal 3 400000
def insolvency : Recovery third 0 := .loss 2 (by decide) 400000 (by decide)

theorem loan_example :
    (Recovery.ordinary : Recovery third 0).gross 1 = some 400000 ∧
    (Recovery.ordinary : Recovery third 0).gross 2 = some 400000 ∧
    insolvency.gross 0 = some 0 ∧ insolvency.gross 1 = some 600000 ∧
    insolvency.gross 2 = some 0 ∧
    burden third 2 400000 (fun _ => 0) 0 = 600000 ∧
    burden third 2 400000 (fun _ => 0) 1 = 600000 ∧
    burden third 2 400000 (fun _ => 0) 2 = 0 := by decide

theorem contractor :
    let pair := effectiveSetoff (start 3 1200000) 0 1200000
    pair.2 = 0 ∧ (∀ i, pair.1.claimAmount i = 0) ∧
    settle pair.1 third 0 .ordinary none = .statutory (Recovery.ordinary (shares := third)
      (payer := 0)).gross :=
  ⟨rfl,(full (face := 1200000) (0 : Fin 3) 1200000 (by decide)).2,rfl⟩

def mixed (i : Fin 3) : List Act :=
  if i = 0 then [] else if i = 1 then [.transfer "имущество"] else [.work "работа"]

theorem private_terms :
    settle ((start 3 1200000).post 0 1200000) third 0 .ordinary (some mixed) =
      .agreement mixed ∧
    let loan := fun i : Fin 2 => if i = 1 then [Act.loan 25] else []
    settle ((start 2 50).post 0 50) (Division.equal 2 25) 0 .ordinary (some loan) =
      .agreement loan := ⟨rfl,rfl⟩

theorem rounding_gap :
    (Recovery.loss 2 (by decide) 1 (by decide) : Recovery third 0).gross 1 = none ∧
    ¬ ∃ b, bonus (2 : Fin 3) 1 b ∧
      ∀ i, (if i = 2 then 399999 else 400001) ≤ burden third 2 1 b i := by
  refine ⟨rfl,?_⟩
  rw [simultaneous _ _ _ _ (by decide)]
  intro h
  have t := h.2
  change 2 ≤ 1 at t
  omega

end Obligations.Audit.BookLossShare
