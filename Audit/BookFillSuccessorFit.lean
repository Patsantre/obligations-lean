import Audit.BookFillSuccessorLaw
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
variable (o : Full (ivFields Id Party V))

def recordedIV : LedgerIV Id Party := fun k =>
  o (.inr (some (.inr (some (some (some (some (.inl k))))))))

def recordedSale : Option Surety.Distribution := o (.inr (some (.inr (some (some (some none))))))

theorem line_exact (k : SuccessorKey) (v : SuccessorValue Id Party k)
    (credit : Option (Option Nat)) (sale : Option (Option Surety.Distribution)) :
    ParagraphFields.extendsReport o (lineIV V k v credit sale) ↔
      recordedIV o k = v ∧ (∀ n, credit = some n → o (.inl .credit) = n) ∧
        ∀ y, sale = some y → recordedSale o = y := by
  constructor
  · intro h
    refine ⟨h (.inr (some (.inr (some (some (some (some (.inl k)))))))) _ ?_,
      h (.inl .credit),h (.inr (some (.inr (some (some (some none))))))⟩
    simp [lineIV]
  rintro ⟨val,paid,sold⟩ ((_ | _ | _ | _ | _ | _) | (_ | (i | (_ | (_ | (_ | (_ | (j | l)))))))) a e
  all_goals first | exact paid a e | exact sold a e | simp [lineIV] at e
  by_cases eq : k = j
  · subst j
    simp [lineIV] at e
    exact val.trans e
  simp [lineIV,eq] at e

def fitsIV :=
  fits (financeItem p b m V) terms xs r o ∧ fits (resaleItem p d m V) terms xs r o ∧
  fits (letterItem p m V) terms xs r o ∧ fits (defenceItem m cut V) terms xs r o

def exactCredit := d.remaining.surety + d.toSurety = existing p + min p.suretyPayment.amount b

theorem iv_fit (ok : ResaleOK p d m onDay cut) (cap : b ≤ principal p) :
    fitsIV p terms xs b d m cut r o ↔
      exactCredit p b d ∧ o (.inl .credit) = some (min p.suretyPayment.amount b) ∧
      recordedSale o = some d ∧ recordedIV o = ledgerIV p b d m cut := by
  have div : (assignedValue d m).holderLeft + (assignedValue d m).retainedLeft = d.remaining.surety := by
    simp only [assignedValue]
    omega
  constructor
  · rintro ⟨⟨a,ha,ga⟩,⟨u,hu,gu⟩,⟨v,hv,gv⟩,w,hw,gw⟩
    have ea := (finance_exact p b m ok.cash cap _).mp ha
    have eu := (assignment_exact p d m onDay cut ok _).mp hu
    have ev := (letter_exact p m _).mp hv
    have ew := (defence_exact m cut _).mp hw
    subst a u v w
    obtain ⟨ra,ca,_⟩ := (line_exact o .payment (fundedValue p b)
      (some (some (min p.suretyPayment.amount b))) none).mp ga
    obtain ⟨ru,cu,su⟩ := (line_exact o .assignment (assignedValue d m)
      (some (newCredit p ((assignedValue d m).holderLeft + (assignedValue d m).retainedLeft + d.toSurety))) (some (some d))).mp gu
    have rv := ((line_exact o .advice (notifiedValue p m) none none).mp gv).1
    have rw' := ((line_exact o .defence (defenceValue m cut) none none).mp gw).1
    have e := (cu _ rfl).symm.trans (ca _ rfl)
    rw [div] at e
    have exactSum : exactCredit p b d := by
      unfold newCredit at e
      split at e
      · unfold exactCredit
        have := Option.some.inj e
        omega
      contradiction
    refine ⟨exactSum,ca _ rfl,su _ rfl,?_⟩
    funext k
    cases k <;> assumption
  rintro ⟨eq,credit,sold,fields⟩
  refine ⟨⟨_,(finance_exact p b m ok.cash cap _).mpr rfl,?_⟩,
    ⟨_,(assignment_exact p d m onDay cut ok _).mpr rfl,?_⟩,
    ⟨_,(letter_exact p m _).mpr rfl,?_⟩,⟨_,(defence_exact m cut _).mpr rfl,?_⟩⟩
  · exact (line_exact o .payment (fundedValue p b) (some (some (min p.suretyPayment.amount b))) none).mpr
      ⟨congrFun fields .payment,fun _ e => credit.trans (Option.some.inj e),fun _ e => by cases e⟩
  · apply (line_exact o .assignment (assignedValue d m)
      (some (newCredit p ((assignedValue d m).holderLeft + (assignedValue d m).retainedLeft + d.toSurety))) (some (some d))).mpr
    unfold exactCredit at eq
    rw [div,eq,newCredit,if_pos (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact ⟨congrFun fields .assignment,fun _ e => credit.trans (Option.some.inj e),
      fun _ e => sold.trans (Option.some.inj e)⟩
  · exact (line_exact o .advice (notifiedValue p m) none none).mpr
      ⟨congrFun fields .advice,(fun _ e => by cases e),fun _ e => by cases e⟩
  exact (line_exact o .defence (defenceValue m cut) none none).mpr
    ⟨congrFun fields .defence,(fun _ e => by cases e),fun _ e => by cases e⟩

end Obligations.Audit.BookFill
