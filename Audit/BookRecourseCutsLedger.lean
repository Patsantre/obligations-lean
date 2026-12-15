import Audit.BookSolidaryCutsComplete
import Audit.BookLossShareTests
namespace Obligations.Audit.BookRecourseCuts
open PluralObligation Recourse BookSolidaryCuts BookDemand BookLossShare
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k face : Nat}

theorem payments (a : Ledger n face) (es : List (ExternalEvent n))
    (ok : valid a es) (j : Fin n) :
    (replay a es).attributed j = a.attributed j + credited es j := by
  induction es generalizing a with
  | nil => simp [replay,credited]
  | cons e es ih =>
    change (replay (a.afterEvent e) es).attributed j = _
    rw [valid] at ok
    rw [ih _ ok.2]
    cases e with
    | demand => rfl
    | judgment => rfl
    | satisfied i q =>
      have exactPay : a.creditable i q = q := ok.1
      simp only [Account.afterEvent,Account.post,Account.attributed,List.foldr,exactPay,
        credited,BookMatrix.single]
      by_cases eq : i = j
      · subst i; simp;omega
      simp [eq,Ne.symm eq]

theorem notMore (es : List (ExternalEvent n)) (j : Fin n) :
    credited es j ≤ cash es := by
  rw [← byDebtor]
  exact BookMatrix.le_total _ j

variable (es : List (ExternalEvent n)) (payer : Fin n) (counter : Nat)

def accountAt (face : Nat) := replay (opening n face) es
def closing (face : Nat) := effectiveSetoff (accountAt es face) payer counter
def complete (face : Nat) := credited es payer = cash es ∧ face ≤ cash es + counter

theorem applied (ok : valid (opening n face) es) :
    (accountAt es face).attributed payer = credited es payer ∧
    (accountAt es face).remaining = face - cash es ∧ cash es ≤ face := by
  have le : cash es ≤ face := Nat.le_trans (cash_bound _) ((exact_threshold ..).mp ok).2
  exact ⟨(payments _ es ok payer).trans (Nat.zero_add _),balance _ _,le⟩

theorem completeExact (ok : valid (opening n face) es) :
    (closing es payer counter face).1.attributed payer = face ↔ complete es payer counter face := by
  obtain ⟨a,b,l⟩ := applied es payer ok
  have cap : (closing es payer counter face).1.attributed payer =
      (accountAt es face).attributed payer + min counter (accountAt es face).remaining := by
    simp [closing,effectiveSetoff,Account.post,Account.attributed,Account.creditable,Account.claimAmount,Nat.add_comm]
  rw [cap,a,b]
  have le := notMore es payer
  unfold complete
  omega

theorem closed (ok : valid (opening n face) es) :
    let out := closing es payer counter face
    out.1.remaining = face - (cash es + counter) ∧ out.2 = cash es + counter - face ∧
      (∀ i, out.1.claimAmount i = 0) ↔ face ≤ cash es + counter := by
  obtain ⟨_,b,l⟩ := applied es payer ok
  have e := extinguish (accountAt es face) payer counter
  change (closing es payer counter face).1.remaining = _ ∧ (closing es payer counter face).2 = _ ∧ _ at e
  rw [b] at e
  dsimp only [Account.claimAmount]
  constructor
  · intro h
    have := h.2.2 payer
    omega
  intro h
  exact ⟨by omega,by omega,fun _ => by omega⟩

end Obligations.Audit.BookRecourseCuts
