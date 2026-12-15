import Audit.BookFillTitleItems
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

def titleAt (k : TitleKey) : TitleValue Id Party k :=
  o (.inr (some (.inr (some (some (some (some (.inr (.inl k)))))))))

def pin : TitleKey → Option (ClaimTransferConsistency.Result Party)
  | .time => none
  | .form => atMove (document p d m cut g)
  | _ => some (assignedValue d m)

theorem line_title (k : TitleKey) (v : TitleValue Id Party k)
    (state : Option (ClaimTransferConsistency.Result Party)) :
    ParagraphFields.extendsReport o (titleLine V k v state) ↔
      titleAt o k = v ∧ ∀ a, state = some a → recordedIV o .assignment = a := by
  constructor
  · intro h
    refine ⟨h (.inr (some (.inr (some (some (some (some (.inr (.inl k))))))))) _ ?_,
      h (.inr (some (.inr (some (some (some (some (.inl .assignment))))))))⟩
    simp [titleLine]
  rintro ⟨val,assign⟩ (i | (_ | (l | (_ | (_ | (_ | (_ | ((_ | _ | _ | _) | (j | z))))))))) a e
  all_goals first | exact assign a e | simp [titleLine] at e
  by_cases eq : k = j
  · subst j
    simp at e
    exact val.trans e
  simp [eq] at e

local notation "I" => titleItem p d m onDay cut g acct V

theorem title_output (deal : ResaleOK p d m onDay cut) (ok : TitleOK p d m cut g acct)
    (k : TitleKey) (v : (instanceAt (titleRoot k) (I k).src.args).Outcome)
    (w : Witness (instanceAt (titleRoot k) (I k).src.args).model (input (I k) terms xs r) v) :
    (I k).src.report v =
      titleLine V k (titleLedger p d m onDay cut g acct k) (pin p d m cut g k) := by
  cases k with
  | ban =>
    obtain ⟨a,b⟩ := ban_result p d m onDay cut g deal w
    change titleLine V .ban v.2 (some {assignedValue d m with holderLeft := v.1.2.2.1}) = _
    rw [a,b]
    rfl
  | time =>
    have h := stage_result p d m onDay cut g acct ok w
    exact congrArg (fun y => titleLine (Id := Id) (Party := Party) V .time y none) h
  | form =>
    have left : v.1 = document p d m cut g := w.1.1
    have right : effectValue p d m cut g = .ok v.2 := w.2 [] () (.purchaser _) rfl
    change titleLine V .form (.ok v.2) (atMove v.1) = _
    rw [left,← right]
    rfl
  | money =>
    have right := turnover_result p d m cut g acct ok w
    have h : v.2.1 = m.buyer := w.1.2.1
    change titleLine V .money (.ok v.2.2) (some {assignedValue d m with holder := v.2.1}) = _
    rw [← right,h]
    rfl
  | risk =>
    have right := risk_result p d m cut g w
    have h : v.earlier = (riskAt p d m cut g).history.first := w.1.1
    change titleLine V .risk (.ok (some v)) (some {assignedValue d m with
      holder := v.earlier.recipient,holderLeft := v.earlier.units}) = _
    rw [← right,h]
    rfl

theorem title_fit (deal : ResaleOK p d m onDay cut) (ok : TitleOK p d m cut g acct) (k : TitleKey) :
    fits (I k) terms xs r o ↔ titleAt o k = titleLedger p d m onDay cut g acct k ∧
      ∀ a, pin p d m cut g k = some a → recordedIV o .assignment = a := by
  rw [← line_title]
  constructor
  · rintro ⟨v,w,h⟩
    rw [title_output _ _ _ _ _ _ _ _ _ _ deal ok k v w] at h
    exact h
  intro h
  obtain ⟨v,w⟩ := (instanceAt (titleRoot k) (I k).src.args).registered.realizable (entry _).proved
    (input (I k) terms xs r) (title_ready p terms xs d m onDay cut r g acct ok k).1
  exact ⟨v,w,by rw [title_output _ _ _ _ _ _ _ _ _ _ deal ok k v w]; exact h⟩

end Obligations.Audit.BookFill
