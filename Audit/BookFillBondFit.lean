import Audit.BookFillBondLines
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

open SuretyConsistency
variable (hearing : Surety.Hearing Id Party) (out : PostedPayments Id Party)
  (pool : Surety.Balances) (cash : Nat) (r : Profile)
variable (b other : Nat) (c : BookPayments.Contract) (a n : Nat)
variable (tail : (k : Bool ⊕ Option (Option (Option (Option X)))) →
  types Id Party (chain Id Party (saleKind V)) k)
local notation "O" => fullRecord p b other c a n tail

theorem sale_fit (lastOK : matchesLast p out b) :
    fits (saleItem p out pool cash V) terms xs r O ↔
      bookBalance p out = .ok pool ∧ tail (.inr (some (some (some none)))) = payout terms pool cash r := by
  constructor
  · rintro ⟨y,h,g⟩
    have e : some (min p.suretyPayment.amount b) =
        (if (bookBalance p out).toOption = some pool then
          out.file.journal.getLast?.map (·.amount) else none) := g (.inl .credit) _ rfl
    have j : tail (.inr (some (some (some none)))) = y :=
      g (.inr (some (.inr (some (some (some none)))))) _ rfl
    refine ⟨?_,j.trans (sale_result p terms pool cash r h)⟩
    split at e
    · rename_i ok
      cases eq : bookBalance p out <;> simp [eq,Except.toOption] at ok
      rw [ok]
    contradiction
  rintro ⟨eq,h⟩
  obtain ⟨y,w⟩ := proceeds_realizable _ (sale_valid p terms pool cash r)
  have e : tail (.inr (some (some (some none)))) = y := h.trans (sale_result p terms pool cash r w).symm
  refine ⟨y,w,?_⟩
  change ParagraphFields.extendsReport O (saleLine p out pool V y)
  rintro ((_ | _ | _ | _ | _ | _) | (_ | (k | (_ | (_ | (_ | (_ | l))))))) v hit
  unfold matchesLast at lastOK
  all_goals simp [saleLine,eq,Except.toOption,lastOK] at hit
  all_goals first | contradiction | subst v; exact e | subst v; rfl

def afterBond := exceptFor afterActor bondRoot
def afterSale := exceptFor afterBond saleRoot
theorem wantBond : afterActor bondRoot := (actors_exact ..).mp rfl
theorem wantSale : afterBond saleRoot := ⟨(actors_exact ..).mp rfl,by intro bad; cases bad⟩

variable (s : Supply Id Party (saleFields Id Party V) afterSale)
noncomputable def withBond : Supply Id Party (saleFields Id Party V) afterActor :=
  add bondRoot (bondItem p hearing V) (add saleRoot (saleItem p out pool cash V) s)

theorem bond_all_ready :
    allReady terms xs r (withBond p hearing out pool cash s) ↔ allReady terms xs r s := by
  obtain ⟨h,g⟩ := bond_ready (V := V) p terms xs hearing out pool cash r
  unfold withBond
  rw [add_ready bondRoot _ _ terms xs r wantBond (leader_root bondRoot),
    add_ready saleRoot _ _ terms xs r wantSale (leader_root saleRoot),
    and_iff_right h,and_iff_right g]

theorem bond_all_fit (lastOK : matchesLast p out b) :
    allFit terms xs r (withBond p hearing out pool cash s) O ↔
      heard p hearing = .ok b ∧
      (bookBalance p out = .ok pool ∧ tail (.inr (some (some (some none)))) = payout terms pool cash r) ∧
      allFit terms xs r s O := by
  unfold withBond
  rw [add_fits bondRoot _ _ terms xs r wantBond (leader_root bondRoot),
    add_fits saleRoot _ _ terms xs r wantSale (leader_root saleRoot),bond_fit,
    sale_fit _ _ _ _ _ _ _ _ _ _ _ _ _ lastOK]

end Obligations.Audit.BookFill
